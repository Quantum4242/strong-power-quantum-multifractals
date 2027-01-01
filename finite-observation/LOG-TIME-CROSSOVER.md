# A universal logarithmic-time Gaussian crossover for strong-power quantum walks
2027-01-01. Supplement B: analytic proof. This extends the actual probability scaling theorem in [MULTIPLICATIVE-DEPHASING.md](../strong-power-probability/MULTIPLICATIVE-DEPHASING.md) and the [commuting global-coupling stability theorem](../coupling-stability/COUPLING-STABILITY.md). Motivation: a thermodynamic or fractal limit of an infinite-time average alone does not explain how a physical finite observation develops this structure. The new theorem fixes the Hamiltonian energy scale and determines the complete crossover of the measurement entropy, return probability, and distance to the Cesàro state. It applies to arbitrary fixed ordinary connected base graphs, subject to the explicitly stated visible-zero condition; integral spectrum and multiplicative independence are unnecessary.

**中文摘要。** 固定一个普通连通图 G，构造任意层强积，使邻接哈密顿量始终具有有界的能量尺度。若起点不可见 I+A(G) 的零特征值，则由起点的局域谱权定义随机能标 Y=log(ρ/|λ|)，均值 μ、标准差 σ。观测时长在 T_k=exp(kμ+zσ√k) 的尺度上，有限窗口的真实位置概率向长期平均概率的过渡由标准正态分布函数 Φ(z) 精确控制：Shannon 信息维数趋于 Φ(z)D_1(∞)，回返概率趋于 (1−Φ(z))²，到长期平均位置概率的总变差趋于 1−Φ(z)。同时得到密度矩阵的迹距离极限和真实经验频率分布的极限；并证明这个熵过渡对任意对易、胞元大小子指数的全局耦合严格稳定，粗粒化距离过渡亦稳定。若起点可见零谱，则 Shannon 信息维数始终趋于零（所有观测时长一致）。代数数论中 Baker–Wüstholz 线性对数形式下界用于把一维等比谱推广到一般非整数代数谱。四环强积的转变时长是 3^(3k/4+z√(3k)/4)，五环也满足同一个无量纲高斯过渡。进一步，临界时长下一个跨层匹配耦合可把未解冻的返回概率按 sinc 函数定量地转移到远处的顶点，完全不改变归一化 Shannon 信息维数。上述是解析定理；数值曲线仅作独立复核和说明，主定理的形式化认证范围见[主定理认证表](../manuscript/CERTIFICATION-MAP.md)，尚无独立同行评审。不能将对数时间过渡误称为通常时间比值意义的 cutoff，也不声称任意非对易无序或一般量子混合分类已经解决。

## 1. Setting and conclusions

Let G be a connected ordinary simple graph, m=|V(G)|≥2. Set B=I+A(G) and let ρ=||B||>0 (the Perron root, by primitivity). For k independent coordinate slots the strong-power graph has adjacency B^{⊗k}−I. Normalize it by ρ^k; subtracting ρ^(−k)I only contributes a global phase, so take
\[
 H_k=(B/\rho)^{\otimes k},\quad \|H_k\|=1.
\]
The graph is still the ordinary strong power; normalization is a common energy-unit rescaling, not an additional graph edge. The results involve this specified normalization. In units with ℏ=1, let observation time be t=T_k V, where V has any fixed absolutely continuous probability law on R (in physics take V≥0; V uniform on [0,1] is the finite-window average). Write ρ_k(T_k) for its expected pure density matrix from |x⟩^{⊗k}, and P_{k,T_k} for its position diagonal. Write ρ_k(∞), P_{k,∞} for the Cesàro infinite-time quantities.

Let E_λ be the distinct spectral projectors of B. The visible spectral probability is w_λ=⟨x|E_λ|x⟩. First assume w_0=0. Under weights w_λ define the bounded random variable
\[
 Y=\log(\rho/|\lambda|),\quad \mu=\mathbb E Y,\quad \sigma^2=\operatorname{Var}Y.
\]
Here μ>0 and σ>0: the Perron eigenvalue is visible with positive weight; since |x⟩ is not the Perron vector and w_0=0, a smaller nonzero magnitude is visible. All non-Perron eigenvalues have strictly smaller absolute values because B is primitive. Let Φ be the standard normal cdf. For fixed real z set
\[
 \log T_k=k\mu+z\sigma\sqrt{k},\qquad p=1-\Phi(z).
\]
The **logarithmic-time Gaussian crossover theorem** is
\[
\begin{aligned}
 d_{\rm tr}(\rho_k(T_k),\rho_k(\infty))&\to p,\\
 \operatorname{TV}(P_{k,T_k},P_{k,\infty})&\to p,\\
 P_{k,T_k}(x^k)&\to p^2,\\
 \frac{H(P_{k,T_k})}{k\log m}&\to (1-p)D_1(\infty),
\end{aligned}
\]
where d_tr=||ρ−σ||₁/2 and the previous exact theorem gives D₁(∞)=∫H(p_χ)dχ/log m. Also the distribution of empirical position frequencies converges weakly to p δ_{e_x}+(1−p)ν, where ν is that previous theorem's Haar phase pushforward. The same mixture describes every fixed-prefix marginal. Thus it is the observable spatial probability structure, not only the autocorrelation, which exhibits the crossover.

For any finite z the return limit is positive, so all Rényi dimensions of order α>1 (including min-entropy) are still zero. We do NOT claim an all-order finite-window multifractal spectrum here. The fixed-prefix mixture does not assert an exact consistent projective family at finite k.

If w₀>0, the total visible zero-product weight is 1−(1−w₀)^k. The initial state lies within distance 2(1−w₀)^{k/2} of its evolved state up to a common phase for all real times: only the nonzero sector evolves relative to zero. Hence the position distributions tend in TV to the initial delta uniformly over every timing law, and H/(k log m)→0. Small-order Rényi exponents can still behave differently, as in the previous infinite-time theorem.

## 2. The arithmetic separation lemma

For the nonzero real *algebraic* base eigenvalues, constants c>0,C≥0 depending only on B satisfy the following inequality for distinct nonzero normalized spectral products r,s of length k:
\[
 |r-s|\ \ge c(k+2)^{-C}\max(|r|,|s|).                   \tag{1}
\]
Opposite signs give this immediately. For equal signs and unequal magnitudes, use
\[
 L=\log |r/s|=\sum_j n_j\log|\lambda_j|,\quad |n_j|\le k,\quad L\ne0.
\]
Discard λ magnitudes 1 and zero coefficients. Baker–Wüstholz's quantitative theorem for a nonzero linear form in fixed logarithms of algebraic numbers gives |L|≥c₀(k+2)^{-C}; relative difference is 1−exp(−|L|), bounded below by (1−e^(−1))min(1,|L|). All equal-product degeneracies are grouped before using (1), so the lemma does not need independent logs. The number M_k of distinct products is at most (k+1)^m (count the base eigenvalue multiplicities). In particular polynomially many sectors, even though the number of vertices is m^k. The algebraicity of graph adjacency spectra is exactly what permits this relative gap estimate; arbitrary transcendental spectra with exceptionally close products are not covered.

Primary source: A. Baker and G. Wüstholz, *Logarithmic forms and group varieties*, J. Reine Angew. Math. **442** (1993), 19–62, [DOI:10.1515/crll.1993.442.19](https://doi.org/10.1515/crll.1993.442.19). Only the fixed-logarithm polynomial bound is used.

## 3. Coherent slow sector plus dephased fast sector

Initially take V uniform on [0,1]. For each distinct normalized product energy e let ψ_e=P_e|x^k⟩, w_e=||ψ_e||². These components are mutually orthogonal. Their distribution of −log|e| is exactly the distribution of S_k=Σ_{j=1}^k Y_j with independent copies of Y (orthogonality also proves this if several tuples have the same product). Choose b_k=D log(k+2), with D arbitrarily larger than C+m+3. Define
\[
 L_k=\{e:T_k|e|\le e^{-b_k}\},\quad
 F_k=\{e:T_k|e|\ge e^{b_k}\},\quad
 M_k'=\text{remaining energies}.
\]
Use p_L,p_F,p_M for their initial weights and ψ_L=Σ_{e∈L}ψ_e. Since b_k=o(√k), the central limit theorem gives p_L→p, p_F→1−p, p_M→0. Boundary choices are immaterial: continuity of the limiting distribution suffices.

Let Γ_F=Σ_{e∈F}|ψ_e⟩⟨ψ_e|. In trace norm,
\[
 \|\rho_k(T_k)-(|\psi_L\rangle\langle\psi_L|+\Gamma_F)\|_1=o(1).       \tag{2}
\]
Here are explicit bounds. Remove middle components of the evolved state; the discarded norm is √p_M and the trace-norm error of the unnormalized retained outer product is at most 2√p_M. In the slow vector every phase differs from 1 by at most e^(−b_k) on 0≤t≤T_k; replacing just the slow-slow block by the coherent projector costs at most 2e^(−b_k). Every cross term between distinct retained energies with at least one fast index has a scalar averaging factor bounded by 2/(T_k|e−e'|)≤(2/c)(k+2)^C e^(−b_k) by (1). Each outer product has norm √(w_e w_e'); by Cauchy–Schwarz the sum of these norms is ≤M_k≤(k+1)^m. This proves (2) with the sum of the three displayed error bounds. Meanwhile
\[
 \rho_k(\infty)=\Gamma_L+\Gamma_M+\Gamma_F,\quad
 \Gamma_L=\sum_{e\in L}|\psi_e\rangle\langle\psi_e|.
\]
The upper trace-distance limit ≤p follows from (2), |||ψ_L⟩⟨ψ_L|−Γ_L||₁≤2p_L and ||Γ_M||₁=p_M.

For a general fixed absolutely continuous timing law with density f, approximate f in L¹ by probability densities that are finite piecewise constants with bounded support. For each such density the Fourier transform is O(1/|u|) by direct integration, and the support bound controls slow phases. The proof of (2) carries over with constants depending on that density, and the mixture limit in (2) is independent of it. The trace norm between averaged states for f,g is at most ||f−g||₁, uniformly in k and T. Approximate to arbitrary accuracy and conclude (2) for f. No assertion is made for arbitrary atoms or singular timing measures.

There is an exponential form away from the crossover for uniform finite-window observation. If log T_k/k→s<μ, choose a fixed margin δ>0 with s+2δ<μ. Except for an exponentially small spectral weight, S_k≥log T_k+kδ (Chernoff bound for the bounded independent Y_j). The state then stays exponentially close to the initial state uniformly on [0,T_k], by the slow-phase bound and discarded-vector estimate. If s>μ, use a margin with s−2δ>μ; except for exponentially small weight, T_k|e|≥exp(kδ), and (1) and the cross-term bound give exponential convergence in trace norm to the Cesàro state. In particular these are true early/late regimes, not just a pointwise central limit along a subsequence.

## 4. Real-space concentration of the slow coherent state

The slow component lives on low normalized product energies. To see what this means in space, use the coordinate projectors E_λ and define u_λ=E_λ|x⟩ (orthogonal vectors, ||u_λ||²=w_λ). The coordinate expansion of ψ_L is the sum of ⊗_j u_{λ_j} over spectral words with Σ Y_j≥log T_k+b_k. Group the other k−1 coordinates by their spectral word, which gives mutually orthogonal rest vectors. For a fixed other word, the remaining coordinate is a truncated spectral sum v=Σ_{λ:condition}u_λ, with norm² r=Σ_{eligible}w_λ, and ⟨x|v⟩=r. Thus the squared norm of its part outside x is r−r², zero unless the cutoff splits the one-coordinate visible spectrum. Consequently
\[
 \|[(I-|x\rangle\langle x|)_i]\psi_L\|^2
 \ \le \Pr\{S_{k-1}\in I_k\}=O(k^{-1/2}),
\]
where I_k is an interval of length at most maxY−minY around log T_k+b_k (endpoints may be included); the Berry–Esseen bound for bounded iid Y gives the stated uniform bound, since the Gaussian has bounded density. This is a direct spectral proof, not an assumption about spatial localization.

The unnormalized slow probability diag|ψ_L⟩⟨ψ_L| has mass p_L→p>0 and expected Hamming distance (counting differing slots) O(√k). Its normalized law therefore assigns mass→1 to the ball A_k={y:d_H(x^k,y)≤k^{3/4}} by Markov's inequality. This ball has exp(o(k)) vertices (binomial bound), and the normalized slow entropy is o(k) by conditioning on this ball and its complement. Also ψ_L(x^k)=p_L, exactly.

By contrast, P_{k,∞} is ∫p_χ^{⊗k} dh from the previous theorem. Its phase law has no atoms at deterministic probability vectors. Here is a general argument for this fact: if p_χ(y)=1 on a positive-Haar subset of a character component, analyticity of the trigonometric polynomials forces the same identity on the whole component. Along χ_t(λ)=χ₀(λ) exp(it log|λ|), a state K_{χ_t}|x⟩ would then lie in the one-dimensional line spanned by |y⟩ for all t. Grouping distinct absolute magnitudes yields mutually orthogonal nonzero coefficient vectors (visible distinct magnitudes by σ>0); linear independence of their distinct exponential frequencies would put all of them in the same line, a contradiction. There are finitely many y. This works even when the same absolute value has both signs, since within a magnitude the eigenprojections are orthogonal and cannot cancel as vectors. Consequently for EVERY subset C_k of size exp(o(k)),
\[
 P_{k,\infty}(C_k)\le \int \min(1,|C_k|(\max_y p_\chi(y))^k)\,dh(\chi)\to0.       \tag{3}
\]
This applies in particular to A_k. By (2), the finite-window probability of A_k tends to p: the slow term contributes p+o(1); the fast term is a submeasure of P_{k,∞} and contributes o(1). So TV(P_{k,T_k},P_{k,∞})≥p−o(1). Measurement cannot increase trace distance; combining with the upper bound in Section 3 proves both exact distance profiles.

The return formula follows as well. The maximal product-energy atom max_e w_e→0, since the normalized sum S_k has a continuous Gaussian limit (or use Berry–Esseen on singleton intervals). Thus for any output y, P_{k,∞}(y)≤max_e w_e, by |⟨y|P_e|x^k⟩|²≤w_e ⟨y|P_e|y⟩ and orthogonality. In (2) the fast return vanishes, and the coherent contribution is p_L²→p². Trace-norm error bounds error in this measurement.

## 5. Exact entropy profile and empirical measure

The normalized fast diagonal F_k=diag Γ_F/p_F is permutation invariant in the k slots. For fixed r, its reduced density before normalization can be evaluated directly, without enumerating all spectral words: expand Γ_F by pairs of spectral words with equal products and common fast energy. Partial tracing the last k−r slots forces exactly equal tail spectral labels because the u_λ are orthogonal. For two r-slot prefixes a,b, their surviving coefficient is zero unless products of prefix eigenvalues agree (including signs); if equal, the common tail factors sum to
\[
 \Pr(S_{k-r}\le \log T_k-b_k-S_r(a)).
\]
For fixed r this tends to Φ(z)=1−p by the same CLT, uniformly over the finite set of prefix products; the S_r(a) offsets are bounded independent of k. Divide by p_F→Φ(z)>0. The limiting r-slot reduced operator agrees exactly with that of the fully dephased r-fold state. Its position marginal is ∫p_χ^{⊗r}dχ. In other words, all joint fixed-slot probabilities of F_k converge to the same Haar mixture as the infinite-time distribution.

Let η_k be the empirical position frequency vector under F_k. For each monomial of degree r, its expectation differs from the expectation of the corresponding fixed-r-slot sample without replacement by O(r²/k); exchangeability and the previous paragraph give convergence to ∫p^monomial dν(p). Polynomial density on the compact simplex implies weak convergence of η_k to ν. The entropy identity for a permutation-invariant finite distribution is
\[
 H(F_k)=H(\eta_k)+\mathbb E\log\binom{k}{k\eta_{k,1},\dots,k\eta_{k,m}}.
\]
There are polynomially many types, and uniformly over types the logarithm of the multinomial is kH(η_k)+O(m log(k+1)), by the elementary method of types (including zero counts). It follows that H(F_k)/k→∫H(p_χ)dχ. Section 4 gives entropy o(k) and empirical limit δ_{e_x} for the normalized slow diagonal.

Normalize the sum of slow and fast diagonals in (2) by p_L+p_F, which tends to 1. Its entropy lies between the weighted component entropies and their sum plus binary mixing entropy ≤log2, by conditioning on the component. Its empirical measure limit is the corresponding mixture. Finally if probability distributions on m^k points differ in TV by ε, their entropy difference is ≤h₂(ε)+ε k log m (couple equal draws with probability 1−ε and condition on whether they agree). This transfers the entropy profile to P_{k,T_k} by (2) and finishes the theorem. The fixed-prefix limit follows by the slow Hamming count and exchangeability plus the fast marginal convergence.

Quantitatively, T_c=exp(kμ)=N^{μ/log m} where N=m^k. The transition window is of order √k in log T, i.e. multiplicative exp(O(√k)) in T. This is a Gaussian *logarithmic-time* crossover; it is not the usual Markov-chain sharply localized cutoff in T/T_c. Also the Cesàro target itself is generally very far from uniform; the profile above is not a statement that conventional infinite-time observation produces uniform mixing.

## 6. Protection by global couplings and a coherent remote transfer law

Let K_k commute with H_k and be block-diagonal in coordinate cells of maximum size s_k=exp(o(k)); the coupling norm need not be small. The earlier coarse-preservation lemma states that using H_k+K_k instead of H_k preserves all cell masses exactly at each time and under every law. This remains true under the Cesàro law. Accordingly:

* The normalized Shannon entropy profile of H_k+K_k equals that of H_k (difference at most log s_k/(k log m)).
* The TV profile **on cells**, comparing finite-window and Cesàro distributions of H_k+K_k, is exactly p in the limit. Indeed, saturate the slow Hamming ball A_k by all cells meeting it, enlarging its size by at most s_k. It is still of size exp(o(k)), so (3) holds; the same mass difference p persists. Data processing gives the matching upper bound from the original graph's TV. Fine-position TV is at least p in the limit inferior; no equality is asserted in general because the coupling may further resolve a degenerate fast sector.
* For every fixed z the actual finite-window distribution of either Hamiltonian has TV to uniform tending to 1. For the slow part use A_k. For the fast part the limiting type law ν has no uniform atom by the preceding infinite-time study; for any ε>0 choose η>0 so that the event H(type)<log m−η has mass at least 1−ε in the limit. The union of these types has at most polynomial(k)exp(k(log m−η)) vertices. Combine with A_k, then saturate by cells. Actual mass tends to ≥1−ε and uniform mass tends to zero. Let ε↓0. The same argument works for the early/late windows by their established limits.

There is a more explicit physical prediction for C4 strong powers on the group F₂^{2k}, where an added matching is the shift S_c with S_c²=I. Take c=c_k with a nonzero symbol in at least εk slots (e.g. either previous global matching). In the normalized Hamiltonian H_k+g_k S_c, if g_k T_k→γ∈R, including negative γ, then
\[
 P_{k,T_k}^{(g_k)}(x^k)\to p^2 \int \cos^2(\gamma v)\,f(v)dv,\qquad
 P_{k,T_k}^{(g_k)}(x^k+c_k)\to p^2\int \sin^2(\gamma v)\,f(v)dv.     \tag{4}
\]
For uniform [0,1] observation these integrals equal 1/2±sin(2γ)/(4γ), with the continuous value at γ=0. Derive it by e^{it g S_c}=cos(gt)I+i sin(gt)S_c. In (2) repeat the cross-term estimate after decomposing each original eigenspace into the ±1 shift eigenspaces. Between distinct base energies with a fast index, the normalized scaled gap T|e−e'|≥c k^(−C)e^b grows without bound, while the added scaled splitting |2gT| remains bounded. Therefore off-diagonal fast/L–F terms still vanish in trace norm. Keep the entire internal fast block as the average of U_c(t)|ψ_e⟩⟨ψ_e|U_c(t)* for each e∈F. Its total probability at either selected vertex is bounded by 2[P_{k,∞}(x)+P_{k,∞}(x+c)]→0 using Section 4. The retained coherent slow state is U_c(t)ψ_L up to an o(1) error; it is real before this unitary (real graph projectors). Its amplitude at x is cos(gt)p_L+i sin(gt)ψ_L(x+c). The remote coefficient tends to zero by Hamming concentration, since c differs in at least εk coordinates. Thus both probabilities have (4) by dominated convergence. General f follows by the same approximation by bounded piecewise-constant densities. If |gT|→∞ but log(1+|gT|)=o(√k), choose b_k=o(√k) safely larger than log(1+|gT|)+(C+m+3)log(k+2) and repeat; the same proof plus Riemann–Lebesgue replaces both integrals by 1/2. With truly large gT across this scale, no fine-return crossover is asserted; entropy protection remains exact. Note that a SINGLE graph matching with weight 1 before normalization has g_k=ρ^(−k); at the C4 crossover g_k T_k→0. The nontrivial γ regime (4) describes adjustable physical coupling strength, not ordinary unweighted graphs for arbitrary γ.

Hence an explicit signal can be coherently transferred between two macroscopically different slot configurations by tuning a coupling on the observation time scale, despite an unchanged limiting probability entropy. This is a concrete link between the fractal scaling and controllable transport on model Hamiltonians. No claim of demonstrated hardware implementation, generic decoherence protection, or Euclidean-space transport is made.


**A limited noncommuting extension.** For a block-diagonal K_k that does not necessarily commute with H_k, Duhamel's product formula gives
\[
 \|e^{it(H_k+K_k)}-e^{itK_k}e^{itH_k}\|\le |t|^2\|[H_k,K_k]\|/2.
\]
To check, differentiate the approximate product; its generator differs from H_k+K_k by e^{itK_k}H_ke^{-itK_k}−H_k, norm at most |t|·||[K_k,H_k]|| by integration; integrate once more between unitary propagators. Therefore if the cells have size exp(o(k)) and T_k²||[H_k,K_k]||→0, the same finite-window Shannon profile and the TV-to-uniform limit hold for any fixed timing density (truncate V to a bounded interval and then use tightness). The distribution of cell masses is o(1) close in TV to that of H_k. This is a sufficient small-commutator condition, not protection against arbitrary noncommuting perturbations; in particular no assertion about the perturbed *infinite-time* Cesàro state follows.

## 7. Examples and reproducible check

For C4, B has eigenvalues 3,1,−1 with visible weights 1/4,1/2,1/4. Therefore μ=(3/4)log3, σ=(√3/4)log3; N=4^k gives T_c=N^{3log3/(4log4)}≈N^0.59436. D₁(∞)=(4log2−(5/4)log3−1/2)/log4≈0.6487246768 as previously proved. All profiles are specified by the standard Gaussian cdf and this single constant.

For C5, B has eigenvalues 3,φ,−φ^(−1), φ=(1+√5)/2 with visible weights 1/5,2/5,2/5. This is a genuinely noninteger, noncommensurate logarithmic spectrum (3 and φ are multiplicatively independent by taking the quadratic-field norm). Its μ=(4/5)log3 and σ²=(4/25)(log3)^2+(4/5)(logφ)^2. The exact same Gaussian return prediction holds after centering and scaling log T by these graph-specific values. This exhibits why the general arithmetic separation lemma matters.

The script check.mjs groups the C4 actual spectral projectors by type, computing coefficients with BigInt (from the prior Walsh polynomial). The finite-time kernel is sinc(T(e−e')), evaluated numerically, not a quadrature or exact arithmetic proof of the limiting theorem. It checks normalization of the full probability type masses and agreement between independent type-return and binomial spectral-weight formulas. It evaluates full position entropy/TV for C4 depths up to 64, return up to depth 512, C5 noninteger return up to depth 64, and joint matching energy/shift counts via exact integers for the coupled-return example. It never enumerates m^k vertices at those depths. check.json records the output, plot.mjs generates an editable vector figure. Finite-size drift is expected; the plotted Gaussian limits are analytic, numerical points are actual finite-window quantities.

## 8. Prior work and scope

The infinite-time dephasing identity, strong-product spectrum, entropy grouping and previous C4 scaling formula are prior results and are not claimed again as new. Standard CLT, Berry–Esseen, linear forms in logarithms, entropy conditioning and Cesàro averages are classical tools. Credit Godsil, [Average mixing of continuous quantum walks](https://doi.org/10.1016/j.jcta.2013.05.006), and Baker–Wüstholz (Sec.2). The earlier [priority comparison](../strong-power-probability/PRIORITY-AND-SCOPE.md) distinguishes quantum carpets, geometric fractal lattices, and classical strong-product spectral results from these actual probability measures. Initial focused literature lookup did not identify the specific joint Gaussian entropy/TV/return crossover theorem, but is not an exhaustive originality audit. Further compare finite-window quantum mixing time/energy normalization, known quantum transport on product networks, and information-theoretic tensor-power asymptotics before a paper.

The candidate new mathematical result is the *joint* asymptotic with a fixed Hilbert-space energy scale, the logarithmic profile, the spectral arithmetic bridge for arbitrary fixed ordinary base graphs, and protected coarse-distance and remote-transfer laws. These are not a claim of solving Godsil–Zhan Q2 or of a thermodynamic equilibrium phase transition. The machine-checked scope of the numbered main results is recorded in the [certification map](../manuscript/CERTIFICATION-MAP.md); the supplementary coupling and remote-transfer statements retain their analytic evidence status where not listed there.
