# Independent verification report / 独立形式化验证记录

The pinned source snapshot was independently rebuilt and replayed on 1 January 2027. This report records verified results from the clean CI job (run ID 53111258244, job ID 164465506438; status completed, conclusion success). The source snapshot is identified by the [SHA256 manifest](../lean/SOURCE-SHA256.txt), not by the repository in which the clean build ran.

| Check | Observed result |
|---|---:|
| Unique source files matching SHA256 | 332/332 |
| Clean builds | 332/332 |
| Official independent kernel checks | 332/332 |
| Explicit project axiom reports | 1,299 |
| of which research modules | 1,294 |
| of which reused CyclePilotMatrix | 5 |
| Separately audited pinned external Matveev declarations | 2 |
| Nonstandard axioms in all reports | 0 |

The three source/build/check module sets were checked to be identical. [Module inventory](BUILD-AND-CHECK.tsv) and [full declaration audit extraction](AXIOMS.txt) preserve the relevant evidence with no environment-specific or personal metadata. The external dependency is independently pinned and its authors credited. The only axioms reported are propext, choice/Classical.choice, and Quot.sound.

Exact final verification markers:

```
2027-01-01T08:29:10.8694448Z PASS pinned external signed Matveev dependency
2027-01-01T08:52:48.3822964Z PASS clean build and independent replay: 332/332
2027-01-01T08:52:48.4361514Z PASS 1299 explicit axiom reports; no nonstandard axioms
```

The public workflow at [.github/workflows/replay.yml](../.github/workflows/replay.yml) provides a separate reproducible invocation; the reported successful build relates to the exact frozen Lean files and pinned dependencies, not to an unobserved future public-repository workflow run.

The [certification map](../manuscript/CERTIFICATION-MAP.md) limits the scope to the seven numbered main theorem families and explicit four-cycle symbolic spectrum, under each stated hypothesis. The result is not independent human peer review, an exhaustive originality determination, or machine certification of every supplementary claim.
