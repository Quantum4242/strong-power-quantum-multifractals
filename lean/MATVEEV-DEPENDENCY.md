# External certified arithmetic dependency

This project uses, and explicitly credits, the public Apache-2.0 software [lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem), Javier Cobos del Álamo and contributors, version v0.1.0 (2026-12-02), exact commit `4ecdc9f1dc6bac40a7f61ca41f620b176704e550`. The theorem is based on E. M. Matveev, Izvestiya: Mathematics 64 (2000), 1217–1269, [DOI](https://doi.org/10.1070/IM2000v064n06ABEH000314). Our original contribution is its application to strong-power spectral gaps and finite-time limits, not the number-theory proof. No external source code is vendored or claimed as our own.

Lean 4.36.0; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` exactly matches the dependency version. Normal Lake reproduction: run `lake update`, check both commits, run `lake exe cache get` and `bash verify.sh`. The independent clean CI builds the source at the exact pinned dependency commit and runs `leanchecker Matveev.StatementSigned` before project replay. The external audit counts are distinct from the research project's counts. See [CI report](../verification/CI-REPORT.md).

External signed theorem audits (independently replayed):

```
'Matveev.matveev_real_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Matveev.matveev_real' depends on axioms: [propext, Classical.choice, Quot.sound]
```
