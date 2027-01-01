# Lean formalization and independent replay

The 332 frozen Lean files match the certified [SHA256 source manifest](SOURCE-SHA256.txt) byte for byte. The [matrix of verification endpoints](../manuscript/CERTIFICATION-MAP.md) identifies the correspondence between the manuscript's main theorem families and concrete Lean declarations. This does not assert certification of every supplementary statement.

## Dependencies

| Dependency | Pinned revision |
|---|---|
| Lean | 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) |
| Mathlib | fc4f59e577feb1a4956671bc04ac18aaaf8cd842 |
| [lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem), v0.1.0 | 4ecdc9f1dc6bac40a7f61ca41f620b176704e550 |

The separately pinned signed Matveev theorem supplies the algebraic spectral-gap bound; it is not a new axiom. See [dependency attribution](MATVEEV-DEPENDENCY.md).

## Independent clean replay

From the repository root on Linux x86-64, with Git, curl, Python 3, Bash, tar with zstd, flock, and an internet connection:

```bash
bash lean/clean-replay.sh
```

The script uses a new temporary project/output directory, verifies the 332 source hashes before building, downloads and verifies exact dependency commits, independently verifies the external theorem, compiles each project module in import-DAG order from empty project outputs, and invokes the official `leanchecker` on every compiled module. It audits the expected 1,299 explicit project reports, checking the standard-axiom set. Build logs are retained in the temporary project directory printed at completion. Set `LEAN_REPLAY_WORK` to a writable directory to reuse the dependency/cache preparation between runs; project output remains fresh.

The [public workflow](../.github/workflows/replay.yml) performs the same procedure. An alternate conventional Lake configuration is supplied:

```bash
cd lean
lake update
lake exe cache get
bash verify.sh
```

Prefer the clean replay script for reproducing the specific independent verification record; an ordinary incremental Lake build is not itself a fresh replay. Do not substitute a different dependency revision or infer a proof beyond the statements actually checked.

The [verification report](../verification/CI-REPORT.md) records the completed clean source verification and evidence counts.
