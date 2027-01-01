# Multifractal quantum probabilities and logarithmic-time information scaling on strong graph powers

## Abstract

We characterize the probability geometry and finite-time information scales of continuous-time quantum walks on strong powers of a fixed connected simple graph. Multiplicative spectral degeneracies give an exact shared-phase representation of the long-time position probabilities, with a separate coherent zero-energy contribution. The total variation distance from uniformity tends to one uniformly over all initial vertices, while repeated starts exhibit explicit Rényi dimensions and a return law governed by the multiplicative spectral rank. On four-cycle powers, the full symbolic singularity spectrum is f(a)=a for 0≤a≤1. With fixed Hamiltonian norm, the return probability, position entropy and distances from the long-time state follow a common Gaussian crossover in logarithmic time. We also obtain the limiting pure-state Rényi entanglement and mixed-state quantum mutual information across macroscopic cuts. Finally, two graph families differing in one bit of a global matching have identical probability scaling spectra but opposite uniform-mixing feasibility. The spectrum of local probability exponents consequently does not determine whether a uniform quantum readout is reachable.

## 1. Introduction

Unitary quantum walks need not converge to a stationary position distribution. The infinite-time average provides a distinct, well-defined observable [1–4], which may remain strongly nonuniform even when uniform mixing occurs at a particular time. This distinction raises two related questions: how does the long-time probability distribution scale with system size, and which aspects of that distribution constrain the attainable finite-time dynamics?

We study these questions for strong powers of a fixed finite connected simple graph. A vertex of the k-fold power is a word of k base vertices, and two distinct words are adjacent when each pair of corresponding coordinates is equal or adjacent in the base graph. This produces an exponentially growing sequence of ordinary graphs from a single finite model. The shifted adjacency has a tensor-product spectrum [5], so product-energy degeneracies control the interference that survives time averaging.

Quantum carpets and transport in geometrically fractal networks have been investigated using spatial and dynamical observables [6–8]. Our observable is the long-time position measure on vertex words; its local exponents refer to the symbolic product metric, without assuming a Euclidean fractal geometry. Bounds on the quantum mixing time of random networks [3] give a related finite-observation problem, and comparisons of quantum and classical long-time distributions for normalized Laplacian walks [4] concern a different Hamiltonian. Here we exploit the exact product spectrum of ordinary adjacency walks to derive probability and information scaling as the number of factors increases.

The results have three parts. Theorems 1–4 establish the shared-phase representation, Rényi dimensions, spectral-rank return law and sharp overlap with uniformity. Theorems 5–6 resolve a common logarithmic-time crossover for position measurements and entanglement information at fixed Hamiltonian norm. Theorem 7 constructs two ordinary graph families having identical symbolic probability spectra and opposite uniform-mixing properties.

We distinguish four forms of uniform mixing. Exact instantaneous mixing requires one positive time yielding the uniform transition matrix for all starts; exact random-time mixing requires one common probability law on positive times yielding that matrix after averaging. The two approximate versions require arbitrarily close approximation by a single time or by finite timing laws, respectively, in a fixed finite-dimensional matrix norm [9]. The infinite Cesàro mean is a separate averaging protocol. The random-time readout here samples the uninterrupted unitary evolution once per realization; it does not describe repeated projective monitoring, as in first-detection walks [10].

## 2. Multiplicative dephasing and probability scaling

### 2.1. Why products of eigenvalues matter

Let G be a fixed finite connected simple graph with m≥2 vertices, A its adjacency matrix, and B=I+A. The k-fold strong power has adjacency A_k=B^{⊗k}−I. With units chosen so that ℏ=1, its instantaneous and long-time transition probabilities are
$$
 P_{k,t}(y|x)=|\langle y|e^{-it A_k}|x\rangle|^2,\qquad
 P_k(y|x)=\lim_{L\to\infty}\frac1L\int_0^L P_{k,t}(y|x)\,dt.
$$
Here x and y are vertex words. The identity shift in A_k contributes only a global phase, so it does not affect these probabilities.

Write B=Σ_λ λE_λ, with spectral projectors E_λ, and Q=I−E_0. The shifted energy of a tensor eigenstate is λ_1⋯λ_k. For example, (3,1) and (1,3) represent different tensor eigenstates of the same shifted energy; their cross terms survive time averaging. Let Γ be the multiplicative group generated by the nonzero spectrum and Γ̂ its compact group of unit-modulus characters. With normalized Haar measure h, define K_χ=Σ_{λ≠0}χ(λ)E_λ. The long-time row admits the following decomposition.

**Theorem 1 (exact probability representation).** For all vertex words x,y of length k, the actual infinite Cesàro probability is
$$
P_k(y|x)=\left|\delta_{xy}-\prod_i Q(y_i,x_i)\right|^2+\int_{\widehat\Gamma}\prod_i |K_\chi(y_i,x_i)|^2\,dh(\chi).
$$
The two summands have masses 1−∏_i Q(x_i,x_i) and ∏_i Q(x_i,x_i). If Qe_x=e_x for a repeated start x^k, P_k is precisely the product-law mixture ∫p_χ^{⊗k}dh, where p_χ(y)=|K_χ(y,x)|².

*Proof.* The projector onto a nonzero product energy r is the sum of tensor projectors with eigenvalue product r; onto zero it is I−Q^{⊗k}. Time averaging cancels the cross terms of distinct total energies. Character orthogonality selects precisely pairs with equal products; the zero-projector term is kept coherently. The mass identities follow from K_χ^*K_χ=Q and orthogonal projections. This argument is independent of numerical degeneracy grouping. See [Supplement A, §1](../strong-power-probability/MULTIPLICATIVE-DEPHASING.md).

If Qe_x=e_x for the repeated start, the character integral is a mixture of iid output words conditional on a shared phase χ. Averaging over χ induces coordinate correlations. The phase is a latent variable in the probability representation rather than an independently tunable physical time. If Qe_x≠e_x, the separate zero-energy term is essential.

### 2.2. How much of the position space is occupied?

For a probability distribution P on a finite set, the Rényi entropy H_α(P) is `log(Σ_y P(y)^α)/(1−α)` for positive α≠1, and H_1(P)=−Σ_y P(y)log P(y). All logarithms are natural. Normalizing by k log m compares this entropy to that of the uniform law on m^k vertices. Orders below one are more sensitive to the spread of small probabilities; orders above one emphasize the largest probabilities.

The total variation distance TV(P,Q)=½Σ_y|P(y)−Q(y)| is zero for identical laws and approaches one when the two laws are increasingly distinguishable. Equivalently, 1−TV(P,Q)=Σ_y min(P(y),Q(y)) measures their probability overlap.

For a repeated start let w=Q(x,x)>0 and p_χ=|K_χ(·,x)|²/w. Define D_α=lim H_α(P_k)/(k log m) for fixed positive order α.

**Theorem 2 (Rényi dimensions and uniformity obstruction).** If w=1,
$$
D_\alpha=\begin{cases}
 \max_\chi H_\alpha(p_\chi)/\log m,&0<\alpha<1,\\
 \int H_1(p_\chi)dh/\log m,&\alpha=1,\\
 0,&\alpha>1 .
 \end{cases}
$$
If 0<w<1, D_α=max(0,[α log w+(1−α)max_χH_α(p_χ)]/[(1−α)log m]) for 0<α<1 and zero for α≥1. In addition,
$$
\lim_{k\to\infty}\min_{x\in V(G)^k}\operatorname{TV}(P_k(\cdot|x),U_k)=1.
$$
Here U_k is uniform on m^k vertices, and the minimum is over all initial words, not merely repeated starts.

*Proof outline.* For a compactly supported prior ν on the finite simplex, grouped empirical types give at most polynomial(k) terms. A largest-moment prior point gives a uniformly positive neighborhood mass and a lower exponential bound; the multinomial theorem gives the matching upper bound. Shannon entropy of the empirical type costs only O(log k). The coherent zero sector contributes a dominant return mass (1−w^k)^2 and its remaining product coefficients have no larger exponential moment than the nonzero mixture. For the TV statement, primitivity of I+A ensures a strictly positive Perron eigenvector of uniquely largest magnitude. A flat component of the character torus would imply a constant-modulus exponential sum with two distinct extreme frequencies; the coefficient at the extreme difference cannot vanish. Thus a zero-invisible start has no latent uniform atom. A most frequent input letter occurs at least k/m times; on those coordinates the ordinary law is a shared-phase mixture plus possibly a delta. Its empirical type avoids uniformity with probability tending to one, whereas the uniform law has empirical type tending to uniform. A start seeing zero has a return mass tending to one instead. Finitely many base starts give uniformity of the limit. Detailed steps, including the sublevel and zero-mode arguments, are in [Supplement A, §§2,4](../strong-power-probability/MULTIPLICATIVE-DEPHASING.md).

The TV convergence is uniform over initial words. It is compatible with uniform mixing at particular times or under a suitable timing law at any finite depth. The Rényi dimensions probe a different aspect of the probability structure: a small set of dominant outcomes can suppress high-order entropies even when a much larger set of low-probability outcomes contributes to low-order entropies.

### 2.3. Returning to the starting vertex

The return probability provides a particularly direct probe of the spectral arithmetic.

**Theorem 3 (spectral-rank return law).** For a repeated start let Λ be its visible nonzero eigenvalues. Set a_λ=E_λ(x,x)/w. The group generated by λ/λ_* for λ∈Λ is T×Z^r. Let τ=|T|, and Σ the covariance of the free integer coordinates of these ratios under a_λ. Then
$$
P_k(x^k|x^k)=(1-w^k)^2+w^{2k}C_k,\quad
 C_k\sim[\tau(4\pi k)^{r/2}\sqrt{\det\Sigma}]^{-1},
$$
with the usual empty-determinant convention for r=0. The relative generator 1 is included in the distribution. The return law is multiplicative spectral rank, not additive gap rank.

*Proof.* C_k is the collision probability of two independent length-k products. Fourier inversion writes it as the Haar integral of the 2k-th power of the modulus of the ratio characteristic function. The unique unit-modulus point is the identity character, because the relative generators generate the whole group and include 1. Near identity the squared modulus equals 1−θᵀΣθ+O(||θ||⁴). Gaussian rescaling gives the integral and τ factor. This argument is the standard lattice local-limit mechanism applied to the actual energy sectors; the detailed proof is [Supplement A, §3](../strong-power-probability/MULTIPLICATIVE-DEPHASING.md).

For w=1 the return decays algebraically as k^{-r/2}, despite the exponential growth m^k of the vertex count; for 0<w<1 it tends to one. The free rank r counts independent multiplicative spectral generators modulo torsion, not independent additive gaps.

## 3. Exact multifractal example and flat-phase geometry

### 3.1. Symbolic probability dimensions

For w=1 the consistent word probabilities define a measure on the infinite symbolic space. Assign distance m^{-ℓ} to distinct infinite words with common-prefix length ℓ. A length-k cylinder consists of all continuations of that prefix, with mass P_k(y_1,\ldots,y_k). Its local probability dimension, when the limit exists, is
$$
 a(y)=\lim_{k\to\infty}\frac{-\log P_k(y_1,\ldots,y_k)}{k\log m}.
$$
Let f(a) be the Hausdorff dimension of the level set with local dimension a. For each p in the latent support, its typical sequences have local probability dimension H_1(p)/log m by the empirical type bound and positive prior neighborhood mass; the typical set has that Hausdorff dimension. Cylinder counting gives the reverse bound f(a)≤a. Hence f(a)=a throughout the available entropy range. We explicitly determine that range for C4.

For the four-cycle C4, write B's eigenvalues as 3,1,1,−1 in binary Walsh order. The latent law has two equally weighted components, distinguished symbols 00 and 11, each with probabilities
$$
p_d=(5+3\cos\theta)/8,\qquad p_{y\ne d}=(1-\cos\theta)/8,
$$
and θ uniform. As θ varies from 0 to π, the distinguished probability decreases from 1 to 1/4 while the other three increase from 0 to 1/4. The latent family consequently spans a continuum between a point mass and uniformity, giving continuously varying local probability exponents. Hence the full spectrum is f(a)=a for 0≤a≤1 with no other local dimensions, and
$$
D_\alpha=1\ (0<\alpha<1),\quad
 D_1=\frac{4\log2-\frac54\log3-\frac12}{\log4},\quad
 D_\alpha=0\ (\alpha>1).
$$
The value D_1≈0.648724676827 follows by integration of the two cosine probabilities. For C4, r=1, τ=2, Σ=3/16, giving C_k∼(3πk)^{-1/2}. These are actual probability dimensions, not box-counts of adjacency images. There is no claim of a nontrivial Euclidean Hausdorff dimension.

![Four-cycle probability scaling and symbolic spectrum](../strong-power-probability/strong-power-probability.svg)

**Fig. 1. Probability scaling on four-cycle strong powers.** (a) Actual Cesàro transition matrix for C4^{⊠3}, with N=64 vertices. Columns and rows are initial and final vertex words, respectively; the clipped color scale is log₂(N P_k(y|x)). (b) Normalized participation entropies H_α/(k log4) for α=1/2, 1, and 2, calculated from exact spectral weights up to depth k=200. (c) The analytic symbolic singularity spectrum f(a)=a. The dimension in (c) is a property of the consistent probability measure, not a pixel box-count.

### 3.2. The small region near uniformity

Total variation approaching one does not specify how rapidly its overlap with uniformity disappears. The shared-phase representation makes this a geometric question in the finite base probability simplex. For a strictly positive reference vector u, define the Fisher norm by |p−u|_F²=Σ_i(p_i−u_i)²/u_i. Write M(s)=ν{|p−u|_F≤s}, where ν is the distribution of the latent probability vector. Thus M(s) is the mass of latent phases for which the base probability looks nearly uniform. Regular variation of index d>0 at zero means M(as)/M(s)→a^d for every fixed a>0 as s decreases to zero.

**Theorem 4 (sharp uniform overlap).** If M is regularly varying at zero of index d>0, and R_k=∫p^{⊗k}dν, then
$$
1-\operatorname{TV}(R_k,u^{\otimes k})\sim M(\sqrt{d\log k/k}).
$$
For the C4 and C5 actual long-time laws respectively,
$$
1-\operatorname{TV}(P_{4,k},U_{4,k})\sim\frac{2}{\pi6^{1/4}}(\log k/k)^{1/4},\quad
 1-\operatorname{TV}(P_{5,k},U_{5,k})\sim\frac{5\sqrt5}{2\pi}\frac{\log k}{k}.
$$
*Proof outline.* For an observed type q, writing D(q||u) for the Kullback–Leibler divergence, the likelihood ratio is ∫exp(k[D(q||u)−D(q||p)])dν. Inside a Fisher ball of radius c√(log k/k), c<√d, Pinsker and regular variation make this ratio uniformly less than one for sufficiently large k. The mixture probability of that event is asymptotically at least the prior mass of any smaller ball. Outside a ball of radius C√(log k/k), C>√d, the reference probability is negligible by the finite-dimensional moderate-deviation bound obtained from its identity covariance in Fisher coordinates. The mixture probability of the inner ball is no greater than M(C'√(log k/k))+o(M(√(log k/k))) for C'>C, by empirical concentration on successive annuli. Squeeze the radii to √d. For C4, M(s)∼2s^{1/2}/(π3^{1/4}) at the quadratic flat point; for C5 the four regular flat points (θ,−θ), θ=±2π/5,±4π/5 give M(s)∼5√5 s²/(4π). Explicit gradients, determinants and all bounds appear in [Supplement D, §§4–5](../phase-information/OBSERVABLE-RANK-AND-OVERLAP.md). Bayesian point-null evidence and singular statistical models provide close context [11–13]; no priority claim for those methods.

The C4 and C5 overlaps vanish at different rates even though both TV distances tend to one. The quadratic degeneracy near the C4 flat phase changes the small-ball exponent relative to the regular C5 flat points. Theorem 4 quantifies this geometry through both the exponent and the prefactor.

## 4. Finite observation and the information-scale transition

### 4.1. A common physical energy scale

To compare finite observation times across depths, we fix the Hamiltonian norm, as in studies of mixing times for normalized adjacency walks [3].

Let ρ=||B|| and take H_k=(B/ρ)^{⊗k}, so ||H_k||=1. Writing $A_k$ for the ordinary strong-product adjacency, we use the same scale factor in both terms: $H_k=\rho^{-k}(A_k+I)=\rho^{-k}A_k+\rho^{-k}I$. Thus replacing $H_k$ by $\rho^{-k}A_k$ changes only the global phase. Assume a repeated initial vertex x with E_0e_x=0. Give each visible eigenvalue λ probability E_λ(x,x), and put Y=log(ρ/|λ|), μ=EY>0 and σ²=VarY>0. A typical product energy has magnitude exp(−kμ) with fluctuations of order √k in its logarithm. Its phase begins to change appreciably on the inverse-energy time scale. Accordingly, define the window scale T_k through
$$
 \log T_k=k\mu+z\sigma\sqrt k.
$$
The dimensionless variable z measures how far the logarithmic observation time lies above or below kμ in units of its spectral fluctuation scale.

Observe at t=T_kV, where V has any fixed absolutely continuous probability law; V uniform on [0,1] is the usual finite-window example. For a physical positive-time experiment one may choose V supported on nonnegative times. Write ρ_{k,T} for the average of the evolved pure-state density matrix over this law, P_{k,T} for its position diagonal, and ρ_{k,∞}, P_{k,∞} for their infinite Cesàro counterparts. Here d_tr(ρ,σ)=½||ρ−σ||_1 denotes quantum trace distance, Φ the standard normal distribution function, and ν the latent probability-vector law from Theorem 1. Write D_1(∞) for the long-time Shannon dimension in Theorem 2.

### 4.2. The common Gaussian transition

**Theorem 5 (Gaussian logarithmic-time profile).** For fixed real z, p=1−Φ(z),
$$
\begin{aligned}
 d_{\rm tr}(\rho_{k,T},\rho_{k,\infty})&\to p,\\
 \operatorname{TV}(P_{k,T},P_{k,\infty})&\to p,\\
 P_{k,T}(x^k)&\to p^2,\\
 \frac{H(P_{k,T})}{k\log m}&\to(1-p)D_1(\infty).
\end{aligned}
$$
The empirical position-frequency law converges weakly to pδ_{e_x}+(1−p)ν, where e_x is the point-mass probability vector at the starting letter. For every fixed prefix length ℓ, the prefix law converges to pδ_{x^ℓ}+(1−p)P_ℓ(·|x^ℓ). In the alternative case where the zero-energy projector has positive initial weight, the actual position distribution converges to the initial point mass uniformly over all observation times, and its normalized Shannon entropy tends to zero.

At z=0, the two distances tend to 1/2, the return probability to 1/4, and the Shannon dimension to D_1(∞)/2. The crossover interpolates between position localization and the long-time, generally nonuniform measure.

*Proof outline.* The principal estimates are obtained in three steps.

First, despite the increasing number of eigenstates, the number of distinct product energies is only polynomial in k. The arithmetic bound for linear forms in algebraic logarithms [14,15] gives polynomial relative separation: distinct nonzero normalized products e,f satisfy |e−f|≥c(k+2)^{-C}max(|e|,|f|) after exact collisions are grouped.

Second, dividing the spectrum according to its logarithmic energy separates slow, coherent components from fast, dephased ones. The central limit theorem applied to the sum of k copies of Y gives masses p and 1−p for those two regions; the logarithmic transition shell of width O(log k) has asymptotically vanishing mass. Fourier integration controls the fast interference terms. Bounded piecewise constant time densities give this estimate first, and L¹ approximation extends it to fixed absolutely continuous timing laws.

Third, the coherent component is localized near the starting word. Conditioning on all but one spectral factor and using the Berry–Esseen bound gives O(k^{-1/2}) for the probability of leaving the initial letter in a coordinate; hence its mass concentrates in a subexponentially sized Hamming region. The Cesàro component places vanishing mass on every such region, which gives the matching lower bound for the two distances. The coherent return amplitude is its spectral mass, while the largest dephased energy atom tends to zero. Orthogonal partial traces give convergence of the fast-prefix marginals, and grouping empirical types then yields the entropy rate. Complete estimates are in [Supplement B, §§1–5](../finite-observation/LOG-TIME-CROSSOVER.md).

![Gaussian log-time crossover](../finite-observation/log-time-crossover.svg)

**Fig. 2. Gaussian finite-window crossover and controlled transfer.** (a) Return probability, (b) position TV distance from the Cesàro law, and (c) Shannon information dimension H/log N, plotted against z=(log T−kμ)/(σ√k) for uniform observation on [0,T]. For C4, μ=3 log3/4 and σ=√3 log3/4; for C5, μ=4 log3/5 and σ²=4(log3)²/25+4(logφ)²/5, with φ=(1+√5)/2. Solid curves represent the limits in Theorem 5; markers are finite-depth spectral calculations. (d) At z=0, the additional commuting matching term gS_c in the model Hamiltonian transfers return probability to a distant vertex as γ=gT varies. Curves and the k=256 examples correspond to the supplementary analytic transfer law ([Supplement B, §6](../finite-observation/LOG-TIME-CROSSOVER.md)); this continuously tunable coupling is distinct from a fixed unweighted graph modification.

### 4.3. Entanglement in one trajectory and correlations in an averaged state

The strong-product coordinates also define a natural tensor decomposition of the Hilbert space. Divide the factors into two blocks. At a given time the global state is pure, and the eigenvalues of either reduced density matrix form its Schmidt probability distribution. We denote the Rényi entropy of that distribution by S_α (with S_1 the von Neumann entropy). Its purity is the sum of squared Schmidt probabilities.

A different quantity is measured after averaging the global density matrix over time: the quantum mutual information I(A:B)=S(ρ_A)+S(ρ_B)−S(ρ_AB), where S is von Neumann entropy. Even a separable mixed state can have nonzero mutual information. Keeping these two observations separate is essential for the next result.

**Theorem 6 (entanglement and information).** In the setting of Theorem 5 cut the k factors into a,b with a/k→η∈(0,1). For an actual single-time pure state, in probability over V and in expectation,
$$
S_\alpha/\log k \to
 \begin{cases}
 r/2,&0<\alpha<1,\\
 (r/2)\Phi(z),&\alpha=1,\\
 0,&\alpha>1 .
 \end{cases}
$$
The mean purity tends to Pr(√η min(Z_1,Z_2)+√(1−η)min(Z_3,Z_4)>z) for four independent standard normals. The infinite-time averaged state is fully separable in the coordinate factors; its quantum mutual information is (r/2)log k+O(1). At the finite window the mixed quantum mutual information divided by log k tends to (r/2)Φ(z).

The different orders reveal different parts of the reduced spectrum. Low-order entropy detects the many small Schmidt weights that have already emerged; high-order entropy is controlled by a surviving large coherent weight. The von Neumann entropy balances the two and follows the Gaussian transition. The infinite-time averaged state is separable, which does not imply that the evolving pure states become unentangled. The averaged state retains correlations between the energy sectors of the two blocks; this is the origin of the logarithmic mixed-state mutual information.

*Proof outline.* Grouping the local eigenstates of the two blocks by equal energies gives a coefficient matrix M_{ef}=√(p_a(e)p_b(f))exp(itef), up to a choice of sign convention and local bases. Here p_a,p_b are the distributions of the corresponding product energies under the initial spectral weights. This reduces the calculation of the Schmidt probabilities to a matrix indexed by distinct energies rather than all coordinate words.

Its purity can be written as an average of exp(it(e−e')(f−f')), with independent energy draws. The infinite-time mean purity equals C_a+C_b−C_a C_b, because the product of the two energy differences vanishes exactly when at least one difference vanishes.

For the finite window, subdivide the two local logarithmic energy axes into rectangles. Fast rectangles have small average purity by the relative-gap estimate, while slow rectangles approach product states. For α<1 a positive-mass fast rectangle supplies an entropy lower bound by singular-value compression. For α>1 a slow rectangle supplies a nonvanishing Schmidt weight, and therefore zero leading logarithmic coefficient. A finite block-label entropy bound squeezes the von Neumann coefficient between the weights of the fast and non-slow regions. The joint central limit theorem for four independent energies gives the stated mean-purity profile.

For the time-averaged state, the character integral is a mixture of tensor-product pure states and is therefore separable. Its eigenvalues are the total product-energy weights. The marginal and joint spectral entropies give the infinite-time mutual information. At finite observation times the same coherent/dephased decomposition and local-bin estimates give each of the two marginal entropies and the joint entropy leading coefficient (r/2)Φ(z)log k. See [Supplement C](../entanglement/ENTANGLEMENT-CROSSOVER.md) and [Supplement D, §3](../phase-information/OBSERVABLE-RANK-AND-OVERLAP.md). Phase-random ensemble purity methods precede this work [16]; our phases are generated by a deterministic product Hamiltonian, not assumed to be independent random phases.

![Entanglement and position correlations](../entanglement/entanglement-crossover.svg)

**Fig. 3. Entanglement and classical position correlations.** (a) Mean pure-state von Neumann entropy and (c) mean positive-order Rényi entropies at z=0, normalized by (1/2)log k for C4; (b) mean pure-state purity at finite logarithmic times. C4 panels use balanced cuts. Pure-state samples show mean ± standard error, with analytic limiting curves from Theorem 6. (d) Infinite-time mean purity of C4 and C5, calculated by exact product-energy counts and compared to the k^{-1/2} and k^{-1} rank laws. (e) The analytic two-coordinate return covariance (1−p)13/128+p(1−p)25/64 exceeds its Cesàro value near the transition, as derived in [Supplement C, §8](../entanglement/ENTANGLEMENT-CROSSOVER.md). (f) Contrasting pure-state entanglement with separability and nonzero mutual information of the averaged state. These are computed or analytic quantities, not experimental observations; the bipartition is of tensor coordinates.

A related question is how much of the latent phase can be recovered from positions alone. Supplement D studies this observable-rank problem: the leading classical position mutual-information coefficient is d_av/2, where d_av averages the generic Jacobian rank of the phase-to-probability map over its components. It also proves full-rank cases and gives a signed-Hamiltonian example of information loss and recovery through controlled initial preparations. The logarithmic Bayesian predictive-information law itself is established prior work [11,12]. These supplementary analytic results help interpret information readout; their proof and precise scope are presented separately from the numbered quantum-information theorem.

## 5. Identical probability dimensions, opposite mixing feasibility

We now examine whether the probability scaling spectrum determines uniform-mixing feasibility. The cubelike clock criterion and the unperturbed four-cycle strong-power mixing result provide the starting point [17,18]. In contrast to quantum search on Kronecker graph families [17], the following construction changes the ordinary unmarked adjacency.

Label each four-cycle vertex by a pair of bits, so that vertices of X_k=C4^{⊠k} are words in (F₂²)^k, with k≥2. In this notation adding a fixed nonzero word modulo two pairs every vertex with precisely one other vertex. If this pair was not an edge before, the operation adds a perfect matching to the graph. Consider two shifts, c_+=(11,…,11) and c_-=(11,…,11,01). The first flips 2k bits and the second flips 2k−1. Both add one edge at each vertex and produce connected, unweighted graphs of degree 3^k; they differ in just one bit of the translation vector.

**Theorem 7 (mixing switch).** Both modified graphs keep the full C4 probability local-exponent spectrum and all positive Rényi dimensions. The even shift admits instantaneous uniform mixing precisely at odd π/4 multiples and hence all four exact/approximate point/random-time mixing modes. The odd shift admits none of the four. In fact their respective long-time returns are asymptotic to (3πk)^{-1/2} and (1/2)(3πk)^{-1/2}.

The equality of spectra concerns probability scaling, not adjacency spectra or pointwise equality of the transition matrices. Both graphs have the same degree and vertex count; nevertheless their timing feasibility is opposite.

*Proof outline.* Commuting translation and unperturbed adjacency preserve all position masses after identifying each two-vertex translation cell, at every time and under any timing law. Thus all normalized Rényi entropies are identical in the limit. A nonnegative Fourier lag invariant under the shift forces any successful time law onto odd π/4 clocks, where the binary Gram of the new generating set is a rank-one update of the nonsingular old Gram. Its determinant is nonzero precisely for even shift weight; in the odd case all allowed clocks yield the same nonuniform probability profile. The compact periodic trajectory and its compact convex hull exclude approximate mixing as well; an explicit linear separator in the formal proof also certifies a positive obstruction to the uniform target. To transfer the full local exponent spectrum, rather than only entropy, use the explicit C4 energy products ±3^a. Under the translation only sectors with a≤1 can merge. Walsh/Parseval coefficient estimates bound these low sectors by O(k²(4/5)^k) times each unperturbed entry, uniformly. The two shifted long-time probabilities therefore have the same local exponents as the original by pointwise polynomial-factor bounds; a last-coordinate change costs at most O(k) by the arcsine prior moment ratio. This preserves every cylinder exponent and the weak cylinder limit, without assuming exact consistency of the perturbed finite-depth cylinder laws. Details and the larger commuting-subgroup theorem are in [Supplement E](../coupling-stability/COUPLING-STABILITY.md).

![Matching switch](../coupling-stability/coupling-probability-panels.svg)

**Fig. 4. Matching-induced mixing switch on 64 vertices.** Columns: original C4^{⊠3}, even matching c_+=(11,11,11), and odd matching c_-=(11,11,01); vertex degrees are 26, 27 and 27. Rows: adjacency, instantaneous probabilities at t=π/4, and long-time Cesàro probabilities. Instantaneous color scale: N P_{k,t}(y|x); Cesàro color scale: log₂(N P_k(y|x)); rows of each probability matrix give final vertices. The two modified graphs share the asymptotic participation dimensions despite their opposite timing feasibility. The [scaling figure](../coupling-stability/coupling-scale.svg) gives the finite-depth entropy curves and scaled return comparison.

## 6. Discussion and limitations

The results can be read as a chain from spectral structure to observable information. Product energy collisions preserve interference under long-time averaging, producing a common-phase probability mixture. Its local geometry controls the probability dimensions and the near-uniform overlap. At finite observation times the same multiplicative spectrum determines a Gaussian transition in logarithmic time, with a corresponding information scale. The matching construction then identifies a limit to what that information can tell us: neither the singularity spectrum nor a Rényi exponent determines whether an exactly uniform readout is reachable.

The analysis is restricted to fixed finite base graphs as the number of factors grows. The energy normalization is essential to the time-window theorem. Its arithmetic separation uses algebraic eigenvalues, as occurs for ordinary graph adjacencies, and is not asserted for arbitrary transcendental Hamiltonians. The symbolic singularity spectrum describes probability scaling in coordinate words; no Euclidean fractal dimension or experimental demonstration is implied.

The coarse-cell preservation mechanism for commuting perturbations does not give general stability under disorder. For instance the Duhamel estimate in Supplement E requires T_k²||[H_k,K_k]||→0 and subexponential cell sizes. This is a finite-window sufficient condition and does not prove stability of the perturbed infinite-time state. It also does not imply general resistance to environmental decoherence.

## Supplementary material and reproducibility

- A: [Multiplicative dephasing, Rényi and fractal proofs](../strong-power-probability/MULTIPLICATIVE-DEPHASING.md). 
- B: [Finite-window proof, energy separation and remote transfer](../finite-observation/LOG-TIME-CROSSOVER.md).
- C: [Pure entanglement, separable dephasing and Rényi proof](../entanglement/ENTANGLEMENT-CROSSOVER.md).
- D: [Observable dimension and sharp overlap](../phase-information/OBSERVABLE-RANK-AND-OVERLAP.md).
- E: [Matching switch and coarse-grained robustness](../coupling-stability/COUPLING-STABILITY.md).

The computational checks are independent of the analytic proofs. Source hashes, scope of the mathematical proofs, and the current formalization status are documented in [the verification record](../verification/CI-REPORT.md) and [the theorem-by-theorem certification map](CERTIFICATION-MAP.md). 

## References

1. C. Godsil, J. Combin. Theory Ser. A 120, 1649–1662 (2013). https://doi.org/10.1016/j.jcta.2013.05.006.
2. G. Coutinho, C. Godsil, K. Guo and H. Zhan, *A New Perspective on the Average Mixing Matrix*, Electron. J. Combin. 25(4), P4.14 (2018). https://doi.org/10.37236/7867.
3. S. Chakraborty, K. Luh and J. Roland, *How Fast Do Quantum Walks Mix?*, Phys. Rev. Lett. 124, 050501 (2020). https://doi.org/10.1103/PhysRevLett.124.050501.
4. M. Faccin, T. Johnson, J. Biamonte, S. Kais and P. Migdał, *Degree Distribution in Quantum Walks on Complex Networks*, Phys. Rev. X 3, 041007 (2013). https://doi.org/10.1103/PhysRevX.3.041007.
5. N. Obata, Interdisciplinary Information Sciences 22, 143–146 (2016), *Quantum Probability Aspects to Lexicographic and Strong Products of Graphs*. https://doi.org/10.4036/iis.2016.S.01.
6. O. Mülken and A. Blumen, Phys. Rev. E 71, 036128 (2005). https://doi.org/10.1103/PhysRevE.71.036128.
7. T. Bannink and H. Buhrman, *Quantum Pascal's Triangle and Sierpinski's carpet*, arXiv:1708.07429. https://arxiv.org/abs/1708.07429.
8. X.-Y. Xu, X.-W. Wang, D.-Y. Chen, C. Morais Smith and X.-M. Jin, *Quantum transport in fractal networks*, Nat. Photonics 15, 703–710 (2021). https://doi.org/10.1038/s41566-021-00845-4; compare A. Rojo-Francàs, P. Pansari, U. Bhattacharya, B. Juliá-Díaz and T. Grass, *Anomalous quantum transport in fractal lattices*, Commun. Phys. 7, 259 (2024), https://doi.org/10.1038/s42005-024-01747-x.
9. G. Coutinho and K. Guo, *Selected open problems in continuous-time quantum walks*, https://doi.org/10.1515/spma-2024-0025.
10. P. Singh, D. A. Kessler and E. Barkai, *Transition in Splitting Probabilities of Quantum Walks*, Phys. Rev. Lett. 137, 090405 (2026). https://doi.org/10.1103/gvzq-n573.
11. B. S. Clarke and A. R. Barron, *Information-theoretic asymptotics of Bayes methods* (1990). https://ieeexplore.ieee.org/document/54897/.
12. W. Bialek, I. Nemenman and N. Tishby, Neural Comput. (2001). https://doi.org/10.1162/089976601753195969.
13. J. Lin, C. Uhler, B. Sturmfels and P. Bühlmann, *Hypersurfaces and their singularities in partial correlation testing* (2014). https://doi.org/10.1007/s10208-014-9205-0; V. E. Johnson and D. Rossell, *On the use of non-local prior densities in Bayesian hypothesis tests* (2010). https://doi.org/10.1111/j.1467-9868.2009.00730.x.
14. A. Baker and G. Wüstholz, J. Reine Angew. Math. 442, 19–62 (1993). https://doi.org/10.1515/crll.1993.442.19.
15. E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*, Izv. Math. 64, 1217–1269 (2000). https://doi.org/10.1070/IM2000v064n06ABEH000314.
16. Y. Nakata, P. S. Turner and M. Murao, Phys. Rev. A 86, 012301 (2012). https://doi.org/10.1103/PhysRevA.86.012301.
17. A. Glos and T. G. Wong, Phys. Rev. A 98, 062334 (2018). https://doi.org/10.1103/PhysRevA.98.062334 (quantum search on Kronecker graphs); C. Godsil and H. Zhan, Electron. J. Combin. (2017), https://doi.org/10.37236/6855 (Cayley clocks).
18. Prior project QWM-11, https://github.com/Quantum4242/four-cycle-strong-product-uniform-mixing; QWM-09, https://github.com/Quantum4242/hamming-cayley-uniform-mixing.

## Verification boundary

The seven numbered main theorem families, together with the explicit C4 symbolic singularity spectrum, have machine-checked Lean proof endpoints under their stated mathematical hypotheses. The source snapshot contains 331 research modules and 1,294 explicit project axiom audits; these modules have been compiled and independently checked locally using the official Lean kernel checker. The independent clean GitHub Actions replay of the pinned source snapshot succeeded ([run 53111258244](../verification/CI-REPORT.md)): all 332 source hashes, compilations and official kernel checks passed, including the reused CyclePilotMatrix module. Its 1,299 explicit audit reports (1,294 research and five reused) contained no nonstandard axioms. The general algebraic spectral-gap formalization uses the separately pinned Lean implementation of Matveev's signed bound [15], `lean-matveev-theorem` v0.1.0 by Javier Cobos del Álamo and contributors (see [dependency provenance](../lean/MATVEEV-DEPENDENCY.md)). The [certification map](CERTIFICATION-MAP.md) identifies the corresponding formal statements. Supplementary results outside its certified scope, including the general support statement in Section 3 and the observable-rank refinements, retain their analytic or computational evidence labels. Formal verification is not independent human peer review.

## Research collaboration and AI use

An independent researcher proposed and directed the study of probability fractals in ordinary graphs and the connections with statistical mechanics and information theory. The research was conducted in collaboration with GPT-6.3 Astra and ChatGPT Dot, with AI assistance in mathematical derivations, Lean formalization, computational verification, literature review and manuscript preparation. Complete independent human verification of the proofs has not been established.
