# Multifractal quantum probabilities and logarithmic-time information scaling on strong graph powers

[中文](README.zh-CN.md) · [English paper](manuscript/paper-en.pdf) · [中文论文](manuscript/paper-zh.pdf) · [Formalization](lean/README.md) · [Certification map](manuscript/CERTIFICATION-MAP.md)

This research preprint studies continuous-time adjacency quantum walks on repeated strong products of a fixed finite connected simple graph. It links spectral-product degeneracy, the long-time position probability distribution, and the finite-time development of measurement and entanglement information.

The main results are:

1. An exact shared-phase representation of the infinite Cesàro probability, including coherent zero energy terms.
2. Uniform-in-start failure of asymptotic long-time uniformity, positive-order Rényi dimensions, and the multiplicative spectral-rank return asymptotic.
3. The actual four-cycle strong-power symbolic Hausdorff spectrum: \(f(a)=a\) for \(0\le a\le1\), with no other local dimensions.
4. Sharp near-uniform overlap and, at fixed Hamiltonian norm, Gaussian logarithmic-time scaling of position and quantum information observables.
5. Two ordinary matching-modified graph families sharing the probability scaling spectra but having opposite four-mode uniform-mixing feasibility.

![Four-cycle strong-power probabilities and dimensions](manuscript/figures/strong-power-probability-en.svg)

The symbolic metric is defined by the strong-product coordinates. These are actual probability dimensions, not Euclidean fractals inferred from adjacency images. The paper does not claim a general graph mixing classification or a first discovery of quantum-walk fractals.

## Contents

- [Manuscript](manuscript/PAPER.en.md), [中文正文](manuscript/PAPER.zh-CN.md), editable TeX and bilingual vector figures in `manuscript/`.
- Supplements [A: multiplicative dephasing](strong-power-probability/MULTIPLICATIVE-DEPHASING.md), [B: finite-window crossover](finite-observation/LOG-TIME-CROSSOVER.md), [C: entanglement](entanglement/ENTANGLEMENT-CROSSOVER.md), [D: observable rank and overlap](phase-information/OBSERVABLE-RANK-AND-OVERLAP.md), and [E: matching switch and robustness](coupling-stability/COUPLING-STABILITY.md).
- [Frozen Lean sources and reproduction guide](lean/README.md).
- [Independent clean verification record](verification/CI-REPORT.md), [axiom audit](verification/AXIOMS.txt), [source/build/kernel inventory](verification/BUILD-AND-CHECK.tsv).

**Verification:** 332/332 pinned source hashes, independent builds and official kernel checks passed in a clean run. The 332 modules comprise 331 research modules and one reused dependency. There were 1,299 explicit project axiom reports (1,294 research and five reused) plus two separately audited external Matveev declarations. Every audit uses only standard axioms. The seven numbered theorem families and explicit C₄ symbolic spectrum are covered within the hypotheses listed in the certification map; other supplementary claims carry separate analytic or computational evidence.

This is a research preprint, not a peer-reviewed publication. The disclosure at the end of the article records collaboration with GPT-6.3 Astra and ChatGPT Dot and independent research direction.

## Reproduction

- Linux x86-64, Bash, Python 3, Git and internet access: `bash lean/clean-replay.sh`. The script downloads the pinned toolchain and dependencies, checks source hashes, and independently recompiles and kernel-replays every module.
- Mathematical checks and figures are described in the [reproduction guide](REPRODUCE.md).
- To verify frozen artifact hashes: `sha256sum -c SHA256SUMS.txt`.

No new license grant is asserted for this repository. External dependencies retain their own licenses; in particular the separately pinned [lean-matveev-theorem](https://github.com/jcobosmeta/lean-matveev-theorem) is Apache-2.0 and its authors are credited in the paper.
