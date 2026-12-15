"""Regenerate the scalar witnesses into a temporary directory and compare.

This optional provenance check does not run Lean. The proof uses the
integer literals in the Lean modules and does not call Python.
"""
import os
from pathlib import Path
from shutil import copytree
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
src = here.parent / "Subthree"
with TemporaryDirectory() as tmp:
    temp = Path(tmp)
    dest = temp / "Subthree"
    copytree(src / "Table", dest / "Table")
    for script in ("genjoint", "splitlarge", "genouter", "gencatalog", "genprice"):
        subprocess.run([sys.executable, "-B", here / (script + ".py")], check=True,
                       cwd=temp, env=dict(os.environ, RAMSEY_TEMP_DIR=tmp))
    contents = ["Catalogue.lean", "RateData.lean"]
    def expected(root):
        return {f.relative_to(root) for f in (root / "Joint").glob("*.lean")}
    if expected(src) != expected(dest):
        raise ValueError("Different lists of generated Joint files")
    files = sorted(expected(src)) + contents
    for name in files:
        if (src / name).read_bytes() != (dest / name).read_bytes():
            raise ValueError(f"Different witness in {name}")
    print(f"Regeneration matched all {len(files)} Lean data files byte for byte.")

