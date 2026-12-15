"""Optionally regenerate the scalar witnesses in a fresh directory.
Requires Python 3.11 or later, NumPy and SciPy. The proof uses Lean alone.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copytree
from subprocess import run
import sys

here = Path(__file__).resolve().parent
source = here.parent

def generated(src):
    return {p.relative_to(src): p.read_bytes()
            for part in ('Small', 'Tail')
            for p in [src / (part+'Table.lean'), *(src / part).glob('*.lean')]}

with TemporaryDirectory() as d:
    root = Path(d) / 'project'
    for dirname in ['Witnesses', 'Paper', 'Subthree/Table']:
        copytree(source / dirname, root / dirname)
    for args in [('numeric.py',), ('tailcert.py',),
                 ('assemble.py', 'small'), ('assemble.py', 'tail')]:
        run([sys.executable, '-B', here / args[0], *args[1:]],
            check=True, cwd=d, capture_output=False, stdout=sys.stderr)
    data = generated(root / 'Subthree')
    target = generated(source / 'Subthree')
    if len(target) != 60 or data != target:
        raise ValueError([p for p in data.keys() | target.keys() if data.get(p) != target.get(p)])
print('Regeneration matched all 60 scalar certificate files byte for byte.')
