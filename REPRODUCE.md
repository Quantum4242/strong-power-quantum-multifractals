# Reproduction guide

## Formal results

Follow [lean/README.md](lean/README.md). The clean replay is the reference for proof certification.

## Numerical and analytic checks

Each supplement contains the original mathematical proof note, archived deterministic or fixed-seed finite verification output, and executable code. The numerical checks are not substituted for the infinite-family proofs. Node.js (modern release with BigInt) runs the `.mjs` scripts; Python 3 with NumPy, mpmath and Matplotlib is used by the entanglement scripts.

Run scripts from their containing directory, to preserve the relative figure/data paths. A typical sequence is:

```bash
(cd strong-power-probability && node check.mjs > check.log && node plot.mjs)
(cd finite-observation && node check.mjs > check.json && node plot.mjs)
(cd entanglement && python3 check.py > check.log && python3 plot.py)
(cd phase-information && node check.mjs > checks.json && node plot.mjs)
(cd coupling-stability && node check.mjs > check.log && node plot.mjs)
```

The original checks include integer spectral grouping, exact coefficient arithmetic and normalization, alongside finite numerical integration and rendering as explicitly marked in the supplements. The figures are explanatory outputs based on these results, not evidence of an experiment or an inferred theorem from a fit. Regeneration may overwrite figure/data files; work in a copy if you want the release hashes preserved.

## Typesetting

The `manuscript/` directory includes the two original editable TeX sources and the localized vector figures used in the PDFs. With Tectonic or XeLaTeX, fonts Noto Serif, Noto Sans, Noto Serif CJK SC and Noto Sans CJK SC, and standard AMS/ctex packages:

```bash
cd manuscript
bash BUILD.sh xelatex
# Alternative:
bash BUILD.sh
```

To regenerate the TeX from the corresponding bilingual Markdown, run `python3 typeset.py` with Pandoc 3.x before the build. The published PDF/TeX release was generated with Pandoc 3.1.11.1 and Tectonic 0.17.0, with all 25 pages visually inspected. PDF binary hashes may differ when regenerated because tools or embedded metadata differ; source and proof manifests remain directly checkable.
