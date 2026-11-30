"""Moves the per-run arrays (raw_*) of ../out/*.npz into ../out/raw/<name>.npz, so that ../out/ keeps only the
estimates used by figures.py (small enough to commit); the raw arrays are optional (re-estimation, other
estimators)."""
import glob, os
import numpy as np

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "out")
os.makedirs(os.path.join(OUT, "raw"), exist_ok=True)
for p in sorted(glob.glob(os.path.join(OUT, "*.npz"))):
    d = dict(np.load(p, allow_pickle=False))
    raw = {k: v for k, v in d.items() if k.startswith("raw_")}
    if not raw:
        continue
    np.savez_compressed(os.path.join(OUT, "raw", os.path.basename(p)), **raw)
    keep = {k: v for k, v in d.items() if not k.startswith("raw_")}
    np.savez(p, **keep)
    print(os.path.basename(p), "->", ", ".join(sorted(raw)))
