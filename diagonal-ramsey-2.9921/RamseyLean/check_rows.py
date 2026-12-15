"""Check the integer transcription in Minima.lean against both manuscript data files."""
import re
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root / 'Subthree' / 'Minima.lean').read_text(encoding='utf-8')


def compare(name, kind, path, expected_count, width):
    rows = []
    for line in (root / 'Paper' / path).read_text(encoding='utf-8').splitlines():
        values = [int(x) for x in line.split()]
        if len(values) != width:
            raise ValueError(f'Wrong number of entries in {path}, row {len(rows)+1}')
        if kind == 'PairRow' and not 0 <= values[0] < 6:
            raise ValueError(f'Wrong variance band in {path}, row {len(rows)+1}')
        rows.append(values)
    if len(rows) != expected_count:
        raise ValueError(f'Wrong number of rows in {path}')
    prefix = f'def {name} : List {kind} :='
    if source.count(prefix) != 1:
        raise ValueError(f'Expected one {name} declaration')
    body = source.split(prefix, 1)[1].split('\n\n', 1)[0]
    expected = []
    for values in rows:
        fields = [str(i) for i in values]
        if kind == 'PairRow':
            fields[0] = '.b' + fields[0]
        expected.append('⟨' + ','.join(fields) + '⟩')
    if re.sub(r'\s+', '', body) != '[' + ','.join(expected) + ']':
        raise ValueError(f'The Lean entries in {name} differ from {path}')
    print(f'All {len(rows)} records in {name} match {path} in order.')


if __name__ == '__main__':
    compare('pairs', 'PairRow', 'minima.txt', 62, 6)
    compare('solo', 'SoloRow', 'single.txt', 7, 4)
