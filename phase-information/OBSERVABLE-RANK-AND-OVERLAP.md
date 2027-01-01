# Observable spectral rank and the sharp near-uniform tail of strong-power quantum probabilities
2027-01-01. Supplement D: analytic proof. Builds on [the strong-power dephasing theorem](../strong-power-probability/MULTIPLICATIVE-DEPHASING.md), [the logarithmic-time crossover](../finite-observation/LOG-TIME-CROSSOVER.md), and [the rank-controlled entanglement theorem](../entanglement/ENTANGLEMENT-CROSSOVER.md). This addresses the physical inverse question: what arithmetic information can one actually read from position correlations, what information is hidden from that measurement, and how does the same phase geometry control quantitative approach (or failure of approach) to uniformity?

**中文摘要。** 已建立强积连续时间量子行走的共同谱相位模型。其推论有三部分。第一，长期平均量子态的跨区量子互信息由乘法谱自由秩 r 控制，而**位置测量的跨区经典互信息**由相位概率映射的各联通分支一般 Jacobian 秩的平均值 d 控制，分别为 (r/2)log k 和 (d/2)log k 的主阶。恒等相位分支必有满秩，许多普通图（秩一或幅值比值独立时）所有分支均满秩；给出一个明确的有符号哈密顿量使单一位置测量丢失一半信息维数，以及用两种受控初态恢复全部谱秩的协议。第二，在之前的对数观测时间窗口，混合量子态自身的总互信息也以 (r/2)Φ(z)log k 启动；与纯态纠缠的高斯启动有同一主阶。第三，若潜在相位概率距离均匀分布的 Fisher 小球质量 M(ε) 具有正指数 d_f 的正则变化，则真实长期平均位置概率与均匀分布的重叠质量满足精确等价
\[
 1-\mathrm{TV}(P_k,U_k)\sim M\!\left(\sqrt{d_f\log k/k}\right).
\]
于是相位的平坦奇点具有直接的物理读出后果。C4 平坦相位二阶退化，得到精确常数 \(2/(\pi 6^{1/4})(\log k/k)^{1/4}\)，补齐之前遗留的对数项与首项常数；C5 有四个非退化平坦相位，得到 \(5\sqrt5/(2\pi)\cdot(\log k/k)\)。这些成果依靠实际强积量子概率及谱关系，非几何图形拼接。解析证明完成；双精度傅里叶类型复核通过；主定理的形式化认证范围见[主定理认证表](../manuscript/CERTIFICATION-MAP.md)；不作穷尽式原创性审查的保证。

## 1. Phase-probability maps and visible information

Let B be a fixed real symmetric matrix, x a starting coordinate, E_λ its eigenprojections; assume the visible zero weight is zero. Write u_λ=E_λ|x⟩ (mutually orthogonal nonzero vectors for visible λ), w_λ=||u_λ||². Choose one visible λ_*, and write relative spectral group Γ_x=⟨λ/λ_*⟩≅T×Z^r. Here T is finite of order τ≤2 for real eigenvalues, and r is the multiplicative free rank from the preceding results. Represent each relative generator by a torsion element t_λ and an integer vector v_λ. The reference generator is 1, represented by t_*=1, v_*=0. The vectors v_λ span R^r. For a character θ on the free torus and a torsion character ε define
\[
 a_y(\epsilon,\theta)=\sum_\lambda
         \epsilon(t_\lambda)e^{i\langle v_\lambda,\theta\rangle}u_\lambda(y),
 \quad p_y(\epsilon,\theta)=|a_y|^2.
\]
Orthogonality implies Σp_y=1. The character average over relative eigenvalues rather than absolute ones gives the *same* strong-power dephasing at fixed length: equality of products of absolute eigenvalues iff equality of products of the ratios, the common factor λ_*^k cancels. Our earlier theorem therefore gives
\[
 P_k(y_1,\dots,y_k)=\int\prod_{i=1}^k p_{y_i}(\epsilon,\theta)\,dh.
\]
This is a physical long-time position distribution represented as conditionally independent coordinate samples with shared latent phase; it is not a claim of independent physical times for the coordinates.

For each torsion component put d_ε=max_θ rank(D_θ p), and d_av=(1/τ)Σ_ε d_ε. Equivalently d_ε is the generic rank on that connected torus. Indeed the Jacobian minors are real analytic and a nonzero minor vanishes only on a Haar-null subset. In the algebraic graph case their derivatives are Laurent polynomials with algebraic coefficients; one can decide the generic rank by nonzero polynomial minors (no sampling-based conjecture needed). At this point it is not asserted that every component of every ordinary graph has full rank.

### 1.1 A direct full-rank theorem for the identity component

On the identity torsion component, p(0)=δ_x, since Σu_λ=|x⟩. For y≠x put L_y(h)=Σ_λ u_λ(y)⟨v_λ,h⟩. This linear map h↦(L_y(h))_{y≠x} has rank r: if all entries vanish, Σ u_λ⟨v_λ,h⟩ is proportional to |x⟩; apply each orthogonal spectral projector to see that all ⟨v_λ,h⟩ coincide, and the reference v_*=0 makes that value zero. Spanning then gives h=0. Choose r independent rows of L and h where none of those linear forms vanish. Taylor expansion at θ=t h gives for those rows
\[
 p_y(th)=t^2L_y(h)^2+O(t^3),\quad
 Dp_y(th)=2tL_y(h)L_y+O(t^2).
\]
The selected minor has a nonzero coefficient at t^r. Consequently d_id=r and
\[
 r/\tau\le d_{\rm av}\le r.
\]
This explains why the ordinary position measurement already sees all free phase directions in at least one component, despite derivatives vanishing exactly at the original delta state. This rank fact is not a generic Fisher-point hypothesis.

For rank r=1 on an ordinary connected graph B=I+A, full rank holds on *every* component. Group eigenvectors by equal absolute magnitude (equal v, since the magnitude map on Γ_x/T is injective). Their signed coefficient vectors a_i are nonzero by orthogonality; the unique largest-magnitude group is the Perron vector and is strictly positive at every output coordinate. Choose y where the smallest-magnitude group has nonzero coefficient. In p_y the extremal difference of their log frequencies occurs in exactly one ordered pair, and its coefficient is nonzero; therefore p_y is nonconstant on that component. Hence d_ε=1.

More generally if there are exactly r+1 distinct visible absolute magnitudes, their r nonreference exponent vectors are linearly independent. Choose the Perron magnitude as reference on an ordinary graph. In local independent coordinates z_i=e^{iθ_i} the amplitudes on any component have form a_0+Σ_{i=1}^r a_i z_i, with real pairwise orthogonal group vectors (torsion chars are signs) and a_0 strictly positive. The coefficient vector of z_i in p is a_0⊙a_i. These r vectors are independent since diag(a_0) is invertible. In the wedge of the r Jacobian columns, the monomial z_1...z_r can only be produced by taking r positive-degree star terms z_i (each derivative term has total Laurent degree at most 1; terms z_i/z_j have total degree 0); differentiation of z_i occurs in column i. Its nonzero coefficient is i^r times the wedge of the independent vectors, proving full rank on every component. In particular this covers the C4 and C5 examples. If the torsion is trivial, there is only the identity component and no extra condition is necessary.

### 1.2 Observable information dimension

Let Q=p(ε,θ) be the random probability vector. Its quantized Shannon entropy has the information-dimension limit
\[
 \lim_{\delta\downarrow0}\frac{H(\lfloor Q/\delta\rfloor)}{\log(1/\delta)}
   = d_{\rm av}.                                               \tag{1}
\]
Here flooring is coordinatewise. Proof on one component: remove its null critical set. On a neighborhood of each regular point, the constant-rank theorem gives d smooth probability-coordinate parameters on which the other probabilities depend smoothly, and r−d unused phase parameters. Restrict to compact smaller coordinate boxes whose chart maps and inverses have bounded derivatives. With Haar measure on the original torus, the d active coordinate marginal on each box or its measurable positive-mass subset has bounded density (integrate over the bounded other r−d coordinates with bounded Jacobian, divide by the fixed subset mass). This holds whether or not the global phase map is one-to-one. The d selected coordinate quantization therefore has atom masses at most Cδ^d and entropy ≥d log(1/δ)−O(1). The entire probability chart is Lipschitz on its compact box, has a covering by O(δ^{-d}) cells of side δ, and thus the upper entropy bound with the same exponent. Cover all but arbitrarily small mass ε by finitely many such compact boxes and partition into measurable disjoint pieces. On the remaining subset use the global Lipschitz phase parametrization (r-dimensional torus) as an upper bound, uniform even after conditioning. The entropy difference on removing the finite label is at most its finite label entropy. First take δ→0 then ε↓0, and average the finitely many torsion labels to obtain (1). Rank zero means a constant map on that component and contributes zero.

## 2. The exact slope of position mutual information

For a bipartition of slots a+b=k, a/k→η∈(0,1), measure positions without observing the latent phase. Denote the two resulting words by Y_A,Y_B. Then
\[
 \lim_{k\to\infty} \frac{I_{\rm pos}(Y_A:Y_B)}{\log k}
         = d_{\rm av}/2.                                       \tag{2}
\]
In contrast the previous theorem gives quantum mutual information of the dephased state I_Q(A:B)=(r/2)log k+O(1). Thus the two asymptotic slopes are a precise operational comparison of observed phase dimensions and available spectral dimensions.

Here is a direct finite-alphabet proof, allowing chart singularities and nonidentifiable phases. Let J_n=I(ε,θ;Y_1,...,Y_n). The conditionally iid law implies exactly I_pos=J_a+J_b−J_k. We prove J_n/log n→d_av/2.

Upper bound globally on any component or conditioned subset: partition phase coordinates into cells of side n^{-1/2}, of cardinal O(n^{r/2}). For a representative phase in each cell let p₀ be its probability and choose q=(1−1/n)p₀+U_1/n. Amplitudes are Lipschitz, so |p_y−p_{0,y}|≤C√(p_{0,y})/√n+C/n; the smooth q satisfies q_y≥c(p_{0,y}+1/n) for n≥2. Therefore D(p||q)≤Σ (p_y−q_y)^2/q_y≤C'/n, uniformly (zero coordinates pose no problem). The conditional mutual information within the cell is at most E D(p^{⊗n}||q^{⊗n})=n E D(p||q) (the actual marginal mixture minimizes averaged divergence over candidate laws, by the KL chain identity). Hence J_n≤(r/2)log n+O(1), also for all conditioned phase subsets. On a compact regular chart of rank d, use active probability coordinates with the same bin size. Remove the zero sets of nonidentically-zero output probability functions, which are analytic and Haar-null; compactify once more so probabilities are bounded below on every remaining active symbol. The active coordinate chart is Lipschitz, and KL per cell again O(1/n) (identically zero output coordinates may be omitted). This gives the sharper (d/2)log n+O(1) bound on the chart.

Lower bound on each compact regular chart: selected d probability coordinates W have a bounded density with bounded support, so h(W) is finite. Their empirical frequencies \hat W estimated from the n actual position outcomes have E||W−\hat W||²≤d/(4n). Data processing, the maximum-entropy bound for a real vector of given second moment (applied to posterior error W−\hat W), and concavity of log give
\[
 I(\Theta;Y^n)\ge I(W;Y^n)
 =h(W)-h(W|Y^n)\ge (d/2)\log n+h(W)-(d/2)\log(2\pi e/4).
\]
Indeed conditioned on any finite outcome the posterior still has a density; the conditional entropy upper bound by error second moment, averaged and Jensen-applied, suffices irrespective of chart boundary. Rank zero is immediate. As in Section 1.2, finite good-chart flag partition covering all but ε phase mass and the global r upper bound squeeze the leading coefficient on each component; the finitely many label information costs are O(1). Then ε↓0, proving J_n and (2).

The classical log-information law itself belongs to Bayesian asymptotic theory, not a discovery here: see Clarke & Barron, [Information-theoretic asymptotics of Bayes methods](https://ieeexplore.ieee.org/document/54897/) (1990), and Bialek, Nemenman & Tishby, [Predictability, complexity, and learning](https://doi.org/10.1162/089976601753195969) (2001), who relate the logarithmic predictive-information divergence to parameter dimension. The candidate novelty here is the concrete spectral-torus rank calculation, identifiability loss/recovery for these *physical* quantum-walk probabilities, and the connection with previously proved spectral-rank entanglement and crossover. The elementary local proof above avoids relying on a global regular parametric model.

### 2.1 Lost dimensions can be recovered by changing preparations

For τ=2, choose the nontrivial torsion character ε₀ and extend it trivially on the free factor. Let U_ε=Σ ε₀(t_λ)E_λ on the visible subspace (extend unitarily on its orthogonal complement). Use a product input with some slots prepared in x and a positive fraction in U_ε^*|x⟩. This shifted input has identical visible spectral weights. In the dephasing representation its position probability conditionally on χ is p_{χε₀^{-1}}, so it interchanges the two disconnected components. When each of the two large readout blocks contains both types of preparation in positive limiting fractions, the combined two-experiment map has rank r on each component (the identity-component theorem applies to one of its submaps). The proof (2) goes through: conditional on χ the two kinds of slots are independent, with two known distributions, use the sum of their per-observation KL bounds and separate empirical frequencies whose combined error is O(1/n). Each block has conditional information r/2 log n+o(log n). Thus the joint position mutual information slope becomes r/2. If τ=1 no change is needed. This protocol needs a known phase-adjusted preparation; it is not a black-box algorithm reconstructing unknown eigenvectors from one localized start.

### 2.2 Explicit loss example (not an ordinary graph)

In a four-dimensional real space start at e₀. Let u=(e₀+e₁)/2, v=(e₀−e₁)/2, a=e₂/√2, b=e₃/√2. The four orthonormal eigenvectors u±a and v±b are assigned eigenvalues ±2 and ±1 respectively. Each visible weight is 1/4. The relative group has rank 1, torsion 2. For the identity component the wavefunction is u+e^{iθ}v, probability (cos²(θ/2),sin²(θ/2),0,0); for the other component it is a+e^{iθ}b, probability (0,0,1/2,1/2), constant. Thus d_id=1,d_other=0, d_av=1/2. A single localized preparation yields classical position MI slope 1/4, exactly half the quantum slope 1/2. The two-component controlled preparation recovers slope 1/2. The two components have disjoint output alphabets, so exact finite MI is log2 plus half the beta(1/2,1/2) Bernoulli mixture MI for the first protocol; for the two-preparation protocol it is log2 plus the full beta-mixture MI using half as many slots per block. Its matrix is real symmetric algebraic but signed, not an ordinary connected zero-one adjacency + I; we make no claim that ordinary graphs necessarily exhibit this loss.

## 3. The same finite-time activation for the averaged quantum mutual information

Retain setting of the previous Gaussian log-window theorems, r≥1, T_k=exp(kμ+zσ√k), each block a,b macroscopic, fixed continuous V density, position start x^k. Let ρ_T be the **mixed** state obtained by averaging the actual pure states e^{iT_k V H_k}|x^k⟩. Then
\[
 \lim_{k\to\infty}\frac{I_Q(A:B)_{\rho_T}}{\log k}
      =(r/2)\Phi(z).                                           \tag{3}
\]
This coefficient is equal to the average pure-state entanglement's coefficient, but the two quantities are not the same measure. In particular it does not imply this much distillable entanglement in the mixed state.

For the global entropy use the previous LOG-TIME-CROSSOVER result: trace-norm approximation by a single coherent slow projected vector plus the dephased sum of fast projected vectors, missing middle weight o(1). They occupy mutually orthogonal *global* spectral subspaces, and the total effective support dimension ≤(k+1)^m. Normalize by the retained weight tending to one. Entropy is the finite flag entropy plus the fast mass Φ(z)+o(1) times the conditional fast spectral Shannon entropy. That conditional entropy is (r/2)log k+O(1): upper by the preceding lattice entropy bound on any fixed positive-weight bin (ENTANGLEMENT-CROSSOVER, Sec.2); lower by the inherited collision bound divided by the squared fast mass and Jensen. The trace-norm o(1) error costs o(log k) by entropy continuity in the polynomial support (the approximation lives in the same support). Hence S(ρ_T)/log k→(r/2)Φ(z).

For a block marginal, use local log-energy-bin projectors of ENTANGLEMENT-CROSSOVER, Secs.4–5. Pinching the A bins of ρ_A increases its entropy by at most the log of the finite number of bins (a pinching is an average of phase unitaries, entropy concavity and the mixture upper bound). The pinched marginal has flag entropy plus the entropies of conditional A bins; each conditional A state is the mixture of its B-bin conditional marginals with the B weights, since nonselective projection on B does not change A. Therefore
\[
 \left|S(\rho_A)-\sum_{ij}P_iQ_j S(\rho_A^{ij})\right|\le
  \log(\# A\text{-bins})+\log(\# B\text{-bins}),
\]
where here ρ_A^{ij} is the averaged marginal of the normalized projected pure-state rectangle. For a fast rectangle, entropy concavity gives S(ρ_A^{ij})≥E_V E_1^{ij}(t), which has leading coefficient r/2 from the earlier fast-rectangle proof (conditioned purity). The upper coefficient is r/2 by its fixed conditional spectral diagonal, also on unresolved rectangles. On slow rectangles the averaged state approaches a local pure state in trace norm, for bounded V and then arbitrary V via tightness; continuity in the polynomial support gives negligible entropy/log k. Finish with the same finite partition squeeze: fast weight→Φ(z), unresolved weight→0. Thus S(ρ_A)/log k and S(ρ_B)/log k have the same limit as S(ρ_T). Subtracting proves (3). Position mutual information for *finite* windows can never exceed (3) by measurement data processing; matching classical lower coefficient is not proved here.

For the previous global matching S_c=S_A⊗S_B commuting with H_k, this mixed-state information coefficient is unchanged at arbitrary g. Before and after adding g S_c, simultaneous local pinching in the ±1 eigenprojectors of S_A and S_B yields exactly the same averaged state, since e^{igt S_c} is a scalar on each pair of flags. The marginal pinched states also coincide. Pinching at most four, respectively two, flags costs bounded von Neumann entropy, so the quantum mutual information differs by at most log4+2log2=4log2 uniformly in k and strength. This connects (3) with the earlier contrasting mixing families.

## 4. A sharp overlap theorem from the geometry near flatness

The preceding results identify the typical dimension of the phase image. A different geometric invariant, its small-ball exponent *at the uniform target*, controls the actual fraction of the long-time probability that still overlaps uniformity. We prove a general sharp theorem for any random probability vector p on a finite alphabet m with distribution ν (not just a spectral model). Let u=(1/m,...,1/m) (the proof works for any strictly positive u),
\[
 |p-u|_F^2=\sum_i (p_i-u_i)^2/u_i,\quad M(s)=\nu\{|p-u|_F\le s\}.
\]
Assume M(s) is regularly varying at zero with exponent d_f>0: M(cs)/M(s)→c^{d_f} for all c>0 (for example M(s)∼C s^{d_f}(\log(1/s))^\ell). Form R_k=∫p^{⊗k}dν, U_k=u^{⊗k}. Then with log natural,
\[
 1-\mathrm{TV}(R_k,U_k)=\sum_y\min(R_k(y),U_k(y))
 \ \sim M\!\left(\sqrt{d_f\log k/k}\right).                      \tag{4}
\]
Unlike the earlier upper/lower exponent bounds for C4, this includes the sharp slowly varying factor and leading constant whenever M has one. In the strong-power physical setting apply it directly to the exact long-time position phase law.

Proof: put r_k=√(log k/k), q=the observed word's empirical frequency. For a word with type q the mixture likelihood ratio is
\[
 R_k(y)/U_k(y)=\int\exp(k[D(q||u)-D(q||p)])\,d\nu(p)
\]
(with zero probabilities interpreted by continuity). Uniformly for q near u, D(q||u)=|q-u|_F²/2+O(|q-u|_F³). For a fixed c<√d_f and |q-u|_F≤c r_k, split the integral at |p-u|_F=B r_k. Pinsker plus equivalence of finite-dimensional norms implies D(q||p)≥C|q-p|_F². Choose B large so p outside the ball costs at least k^{-A} after multiplying by k in the exponent, with A arbitrarily large. Inside, bound by 1. Then the ratio is bounded by
\[
 k^{c^2/2+o(1)}[M(B r_k)+k^{-A}]\to0,
\]
since regularly varying M with positive exponent gives M(r_k)=k^{-d_f/2+o(1)}. (The latter elementary consequence follows from the standard power bounds for regular variation, or its slowly varying representation.) Thus on the whole inner empirical ball the minimum is R_k for large k. For any 0<c'<c, Hoeffding concentration for the finite-alphabet empirical distribution under p inside c' r_k gives probability 1-o(1) of that inner empirical ball, uniformly in p. Hence Δ_k≥(1-o(1))M(c'r_k). This is the sharper lower bound missing from our original four-cycle study.

For the upper bound fix C>√d_f and split the overlap at |q-u|_F≤C r_k. The U_k probability of the exterior is o(M(r_k)), with the needed correct moderate-deviation coefficient: under u put X=(e_Y-u)/√u coordinatewise. It lies in the tangent subspace perpendicular to √u, has mean zero and covariance identity on it. For any unit direction h in that tangent space, log E_u exp(t h·X)=t²/2+O(|t|³) uniformly in direction by boundedness. A fixed finite net of unit directions approximates the norm sufficiently well to retain an exponent >d_f/2; Chernoff at t proportional to r_k yields U_k{|q-u|_F>C r_k}≤k^{-C'^2/2+o(1)} for any fixed C' between √d_f and C. In fact the net constant can be absorbed in o(1) here because it is fixed for the chosen radii. This is negligible relative to M(r_k).

The R_k probability of the inner ball is bounded by M(C'' r_k)+o(M(r_k)) for any fixed C''>C. To check, split the p integral between the ball of radius C'' r_k, the intermediate annulus from C'' r_k to B r_k, and the exterior of B r_k. In the intermediate annulus Hoeffding gives probability O(k^{-c_0(C''−C)^2}) uniformly, and the mass is ≤M(B r_k)=O(M(r_k)) by regular variation, so that contribution is little-o(M(r_k)). In the exterior choose large B for a Hoeffding polynomial exponent greater than d_f/2+1 and integrate mass≤1. This proves the upper bound. Divide both bounds by M(√d_f r_k). Regular variation implies liminf≥(c'/√d_f)^{d_f} and limsup≤(C''/√d_f)^{d_f}; let c'↑√d_f, C''↓√d_f. This finishes (4). No assumption about simple Jacobians, parameter identifiability, or asymptotic Gaussianity of ν.

If M(s)∼C₀ s^d(\log(1/s))^\ell, (4) yields explicitly C₀ d^{d/2}2^{−\ell} k^{−d/2}(\log k)^{d/2+\ell}. If the uniform target is outside compact support, overlap instead decays at least exponentially by empirical-frequency separation and Hoeffding. The theorem does not characterize graphs admitting exact instantaneous uniform reads; it describes actual long-time overlaps, with a potential method transfer to exact flat-phase loci. In algebraic analytic phase models, real log canonical threshold techniques on the squared distance K=|p-u|_F² describe such sublevel asymptotics; see Lin, Uhler, Sturmfels & Bühlmann, [Hypersurfaces and their singularities in partial correlation testing](https://doi.org/10.1007/s10208-014-9205-0) (2014). If their resolution-based volume form Vol(K≤t)∼C t^λ(-log t)^{s−1} is available, set d_f=2λ, ℓ=s−1, after the change t=ε². No general resolution calculation or unverified rationality claim is required for the two examples proved next. This is a use of singular-learning geometry distinct from the information dimension in (1).

## 5. Four-cycle and five-cycle explicit sharp constants

### C4: flatness of order two

Reuse the exact phase curve of the earlier theorem. Its two equiprobable components have distinguished probability (5+3cos θ)/8 and three others (1−cos θ)/8; the uniform point arises at θ=π. With u uniform, the Fisher distance is (√3/2)(1+cosθ). Near π this is (√3/4)(θ−π)², so the normalized Haar small-ball volume is
\[
 M_4(s)\sim \frac{2}{\pi 3^{1/4}}s^{1/2}.
\]
Apply (4) with d_f=1/2:
\[
 1-\mathrm{TV}(P_{4,k},U_{4,k})\sim
    \frac{2}{\pi 6^{1/4}}\left(\frac{\log k}{k}\right)^{1/4}.    \tag{5}
\]
This supplies the sharp log factor and leading prefactor which our previous C4 bounds (k^{-1/4} lower vs (log k/k)^{1/4} upper) did not determine.

### C5: four regular flat phases

For C5 the B eigenvalues 3,φ,−φ^{-1} are visible with weights 1/5,2/5,2/5. Ratios φ/3 and −φ^{-1}/3 have independent log magnitudes by the quadratic field norm, hence relative phase torus is connected and 2-dimensional. Set A=cos(2π/5)=(√5−1)/4, B₁=cos(4π/5)=−(√5+1)/4. The exact phase amplitude at displacement y∈Z/5 is
\[
 K_\theta(y)=\tfrac15[1+2\cos(2\pi y/5)e^{i\theta_1}
                       +2\cos(4\pi y/5)e^{i\theta_2}].
\]
There are three distinct probabilities p₀,p_{±1},p_{±2}. Put c_1=cosθ₁,c_2=cosθ₂,w=cos(θ₁−θ₂). Equating p_{±1}=p_{±2} gives c₁=c₂=c; p₀=1/5 then gives c+w=−1/2 (the other two equal probabilities and normalization imply all are uniform). Equal cosines require θ₂=±θ₁ modulo 2π; the plus case would have c=−3/2, impossible. In the minus case w=2c²−1; solving 2c²+c−1/2=0 gives c=A or B₁. There are exactly four flat phases (θ₁,θ₂)=(θ,−θ) with θ=±2π/5 or ±4π/5.

They are all regular: the gradients of c₁−c₂ and c₁+c₂+2w at these points are proportional to (−sinθ,−sinθ) and (−sinθ(1+4c),sinθ(1+4c)), independent since sinθ≠0 and 1+4c=±√5. To get the exact small-ball constant take the full five-probability derivative J. At c=A write g=2√5 sinθ/25. Its rows up to permutation are (−2g,2g),(0,−g) twice,(g,0) twice. At c=B₁ the same Gram determinant follows with changed signs/permutation and the other sin². With Fisher metric diag(5), 
\[
 \sqrt{\det(5J^TJ)}=\frac{8\sqrt5}{25}\sin^2\theta.
\]
At a regular flat point the small-ball ellipse area is πs²/√det, divided by the phase torus Haar denominator 4π². Because the remaining compact domain is strictly separated from flatness, sum the four disjoint local contributions. Since sin²(2π/5)=(5+√5)/8 and sin²(4π/5)=(5−√5)/8 have reciprocal sum 4,
\[
 M_5(s)\sim \frac{5\sqrt5}{4\pi}s^2,\qquad
 1-\mathrm{TV}(P_{5,k},U_{5,k})\sim
    \frac{5\sqrt5}{2\pi}\frac{\log k}{k}.                        \tag{6}
\]
This quantitatively distinguishes ordinary C4 and nonintegral C5, even though both produce the universal probability information/fractal and entanglement laws of the earlier results. Note the distinct roles of typical phase dimension (for observable information) and local singularity dimension at uniform (for overlap); they are 1 and 1/2 for C4, and both 2 for C5.

## 6. Reproduction, literature and boundary

The companion check.mjs uses the exact finite Fourier quadrature identities for the phase probabilities: on C4 the unconditional type probability is the average over the two distinguished-symbol integrals; Gauss-equivalent equispaced midpoint angle nodes (n+1 nodes) integrate any degree-n Laurent polynomial exactly in exact arithmetic. On C5 the two-dimensional product quadrature with n+1 nodes per angle integrates each monomial whose exponent on each axis has magnitude≤n; group the two pairs of reflected outcomes which contribute no phase information beyond their category. Use log-sum-exp and exact combinatorial formulae for type probabilities (evaluated in floating-point), never expanding m^k vertices. Numerical results check normalization and illustrate classical and quantum MI and the overlap prefactors. The signed example uses the exact beta-binomial formula and the explicit spectra. These are numerical checks, not independent Lean or exhaustive human review; finite convergence may be slow. The script also outputs actual data for the figure.

Attribution: reuse Godsil's spectral-average formula, the prior strong-power Haar dephasing, CLT and rank entropy estimates, Nakata et al.'s phase-random entanglement context, classical Bayesian predictive information and standard concentration/singularity tools. Initial focused source lookup: the general predictive-information law and real log canonical threshold theory are known; do not claim novelty of those tools. The candidate new application is rank visibility and its controlled restoration for actual graph quantum probabilities, time-window total quantum information, and the **sharp overlap from flat phase small balls**, especially the explicit C4/C5 constants and the route from algebraic phase geometry back to mixing. The machine-checked sharp-overlap theorem and C4/C5 constants are listed in the [certification map](../manuscript/CERTIFICATION-MAP.md); the observable-rank and information-loss refinements retain their separate analytic or computational evidence labels. The signed information-loss example is not an ordinary graph, and no general uniform-mixing classification is asserted.
