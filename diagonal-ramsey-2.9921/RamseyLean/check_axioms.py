"""Audit every explicitly named public theorem and lemma in the source."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess

root = Path(__file__).resolve().parent
files = list(root.glob('*.lean'))
for folder in ['Subthree','Overlaps']:
    files.extend((root / folder).rglob('*.lean'))
names = set()
for path in files:
    stack = []
    for line in path.read_text(encoding='utf8').splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        if line.startswith('end ') and stack.pop() != line.split()[1]:
            raise ValueError(f'Unexpected namespace in {path}')
        if match := re.match(r'^(?:theorem|lemma) (\S+)', line):
            name = '.'.join(stack + [match[1]])
            if name in names:
                raise ValueError(f'Duplicate name {name}')
            names.add(name)
    if stack:
        raise ValueError(f'Unclosed namespace in {path}')
if not names:
    raise ValueError('No declarations found')
with TemporaryDirectory(dir=root) as td:
    file = Path(td) / 'Audit.lean'
    file.write_text('import Overlaps\nimport Reduction\nimport Subthree\n\n' +
        ''.join('#print axioms '+name+'\n' for name in sorted(names)),encoding='utf8')
    run = subprocess.run(['lake','env','lean',file.relative_to(root)], text=True,
                         cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(run.stdout, end='')
run.check_returncode()
allowed = {'propext','Classical.choice','Quot.sound'}
checked, used = set(), set()
for line in re.sub(r',\n +', ', ', run.stdout).splitlines():
    if match := re.fullmatch(r"'(.+)' depends on axioms: \[([^]]+)\]", line):
        checked.add(match[1])
        used.update(match[2].split(', '))
    elif pure := re.fullmatch(r"'(.+)' does not depend on any axioms", line):
        checked.add(pure[1])
    elif line.strip():
        raise ValueError(f'Unexpected Lean output {line}')
if used - allowed:
    raise ValueError(f'Additional axioms found {used - allowed}')
if checked != names:
    raise ValueError(f'Audit list differs from the module declarations {checked ^ names}')
print(f'Checked {len(checked)} explicitly named public theorems and lemmas in {len(files)} modules.')
print('Axioms used across those declarations:', ', '.join(sorted(used)))

