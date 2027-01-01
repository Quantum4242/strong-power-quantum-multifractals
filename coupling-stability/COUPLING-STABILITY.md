# Multifractal stability under global coupling and a sharp mixing switch
2027-01-01. Supplement E: analytic proof. The focus is the probability fractal, without prescribing a geometrically fractal graph. Continuation of [the multiplicative-dephasing result](../strong-power-probability/MULTIPLICATIVE-DEPHASING.md) and [physical interpretation](../strong-power-probability/PHYSICAL-INTERPRETATION.md). This round provides a direct mathematical bridge back to uniform-mixing classification.

**Chinese summary.** 在普通四环强积中加入一个跨所有因子的全局匹配连接，得到两类非原强积的连通无权图：两图的长期平均真实概率均保留完整的多重分形谱 f(a)=a（0≤a≤1），所有正阶 Rényi 维数与原图相同；但仅改变一个生成元的一个比特即可使四种均匀混合从全部成立变成全部不成立。前者奇数倍 π/4 完全均匀；后者任意时间或任意随机律均不可能达到甚至任意精度近似均匀。更一般的对易粗粒化定理允许在子指数大小的子群内任意增删普通凯莱连接，严格保持真实概率的粗粒化读出，并保持所有参与熵的极限指数、长期平均全起点 TV→1。并非任意非对易无序的稳定性，也不声称这些图的抽象图距是分形。完成解析证明、独立精确谱复核及可视化，主定理的形式化认证范围见[主定理认证表](../manuscript/CERTIFICATION-MAP.md)。

## 1. Exact coarse-graining under commuting couplings

Let A,B be Hermitian matrices on the same finite vertex basis and assume AB=BA. Suppose the coordinate partition ℘={C} consists of disjoint cells and B is block diagonal in these cells (equivalently, [B,P_C]=0 for each diagonal coordinate projector). For **every** initial vertex (indeed every unit state), every real time t and every cell C,
```
Σ_{y∈C} |(e^{it(A+B)}ψ)_y|² = Σ_{y∈C}|(e^{itA}ψ)_y|².       (1)
```
Proof: e^{it(A+B)}=e^{itB}e^{itA}; commute the cell projector past the unitary e^{itB}. This equality persists under *any* common timing probability law, and under finite-time or Cesàro averaging. No frequency assumption, small operator norm, nondegeneracy, or lower gap bound is needed. It is a simple consequence of commuting unitaries, not claimed as a new result of quantum mechanics.

For distributions P,Q with equal cell masses and cells of size ≤s, every Rényi entropy (including Shannon and min-entropy) differs by at most log s. Indeed if r denotes cell masses, H_α(r)≤H_α(P)≤H_α(r)+log s and likewise for Q: for α≠1 bound the α-power sum inside each cell between its mass power and s^{1−α} times that power, exchanging directions if α>1; Shannon follows by conditional entropy, and the limit cases directly by maximal mass/support. Thus for a sequence N→∞, log s=o(log N) preserves **every normalized Rényi exponent** whenever the original limit exists, under any common observation time law (possibly varied with N). It also preserves probabilities of cell-constant observables, and every uniform-mixing obstruction that such an observable supplies.

### Application to arbitrary ordinary strong graph powers
Fix a connected ordinary base graph G on m≥2 vertices. The prior theorem gives uniform-in-start Cesàro TV→1 for A_k=A(G^{⊠k}). If B_k commutes with A_k and is block diagonal on cells with maximal size s_k=exp(o(k)), then the same *uniform-in-start* TV→1 holds for A_k+B_k. In fact we strengthen the previous argument from a TV event to an event of exponentially small uniform mass:
- For an arbitrary start word, select a letter x occurring ℓ≥k/m times. If w_x=(I−E_0)_{xx}<1 for B_base=I+A(G), the zero spectral projector gives return at least (1−w_x^ℓ)^2. Enlarge that singleton to its cell; uniform mass ≤s_k/m^k→0.
- If w_x=1, the original distribution restricted to those ℓ coordinates is W times a mixture of p_{χ,x}^{⊗ℓ} plus (1−W)δ_{x^ℓ}, by the earlier exact dephasing formula. The phase law has zero mass at the uniform vector (proved in the preceding note using the primitive Perron term). Consequently for each ε>0 there exists a fixed η>0 such that, except with latent probability <ε, H₁(p_{χ,x})≤log m−2η. The empirical type of a conditionally iid word then has entropy ≤log m−η with probability tending to one. The set of such ℓ-words has cardinal ≤(ℓ+1)^m exp[ℓ(log m−η)] by the multinomial type bound. Allowing arbitrary other coordinates, its uniform mass is ≤(ℓ+1)^m exp(−ℓη). The same event contains the delta word for large ℓ. Saturate the event by all cells meeting it; this costs at most s_k in cardinality, so uniform mass still tends to zero. By (1), the modified distribution assigns the same mass to this saturated event as the original. Since m is fixed, take η and convergence uniformly over the finitely many possible dominant letters. Then ε↓0.

Thus neither uniform-in-start asymptotic Cesàro nonuniformity nor each repeated-start entropy exponent requires an exactly factorized perturbed Hamiltonian. For any fixed finite abelian Cayley base, perturb by adding/deleting **any** ordinary generator shifts inside a subgroup H_k of the full product with log|H_k|=o(k). All translation matrices commute, and the perturbation is block diagonal on cosets of H_k. Equation (1) applies exactly at all times. No claim for arbitrary noncommuting edge disorder. For a connectedness-preserving example in C4 powers, take c=(11)^k and s=⌊√k⌋−1 independent one-bit shifts in distinct first s factors, generate H_k by these shifts and c, and add all elements in c plus their span. These 2^s entirely new global shifts have 11 in the untouched coordinates. This is a connected ordinary graph with a number of additional generating connections growing as exp(Θ(√k)), and log|H_k|=O(√k). Its degree 3^k−1+2^s is strictly between 3^k−1 and 4^k−1 for k sufficiently large and is not the degree of a k-fold strong power of a regular four-vertex base.

## 2. Two globally coupled ordinary families: same scaling, opposite mixing

Let G_k=(F₂²)^k, k≥2, N=4^k. Let X_k=C4^{⊠k}, using C4 connection set {01,10}. The nonzero shifts of X_k have all digits in {00,01,10}. The adjacency spectrum is
```
λ_x = ∏_{i=1}^k q(x_i)−1,  q=(3,1,1,−1)
```
in order 00,01,10,11. Add a single generator c_+=(11,...,11), or c_-=(11,...,11,01). Both define ordinary connected unweighted Cayley graphs X_k^+, X_k^− of degree 3^k; the added edge is a *global perfect matching* in each, not present in X_k. They are not X_k and neither can be the k-fold strong power of a fixed regular four-vertex base by the degree formula: 3^k+1 lies strictly between 3^k and 4^k for k≥2. The two graphs are not isomorphic because their uniform-mixing properties differ.

### Complete four-mode classification of the two families (and a single-edge class)
For an arbitrary new involution c with at least one digit 11, suppose it has at least one even-weight two-bit digit. In particular both examples qualify. Let h be 11 in that even-weight factor and zero in others. Then h·c=0, so its sign expectation is invariant under the subgroup {0,c} coupling by (1). In X_k the expectation of this character at an origin-start is the normalized Fourier lag:
```
C_h(t) = E_x exp(it(λ_{x+h}−λ_x))
       = E_{x_i: i≠j} cos²(2t ∏_{i≠j}q(x_i)).
```
Explanation: in factor j, shift 11 interchanges q=3 and −1 and interchanges the two q=1 values, giving two opposite gaps ±4 times the other product and two zero gaps. All terms are nonnegative. Other products have odd absolute value and an event with absolute one has positive measure. Consequently C_h(t)=0 iff t is an odd multiple of π/4, including every real positive or negative time. At this clock all terms vanish. Every successful exact uniform time or Borel random-time law for X_k+c is forced there, the latter a.e. by the same nonnegative expectation.

For a cubelike ordinary graph at t=π/4, the familiar binary Gram criterion is nonsingularity of M=Σ_{g∈S}ggᵀ over F₂. For completeness, with f_t(x)=exp(it λ_x), at that clock
f_t(x+h)/f_t(x)=const(h)·(−1)^{x·Mh}: a generator with h·g=1 contributes the factor exp(−iπ(−1)^{x·g}/2)=−i(−1)^{x·g}. Orthogonality of characters gives nontrivial autocorrelation zero iff Mh≠0. The same holds at odd quarter clocks. The unperturbed Gram M on 2k bits has diagonal 2×2 identity blocks and off-diagonal 2×2 all-ones blocks (there are 3^{k−1} choices for one prescribed bit, and 3^{k−2} for a prescribed pair in two distinct factors; bits inside one factor never both one). Thus M=I+K with K²=0 over F₂, so M^{-1}=M. Adding c changes it to M+ccᵀ. The determinant lemma or direct kernel test gives
```
M+ccᵀ invertible iff 1+cᵀM^{-1}c=1 in F₂,
                         iff wt(c) is even.
```
All odd quarter clock probability profiles are the same for a cubelike adjacency Hamiltonian: λ_x≡|S| mod2 yields p(t+π)=p(t), and real symmetry gives p(-t)=p(t). If c is odd, the updated Gram has one-dimensional kernel generated by M^{-1}c (solve (M+ccᵀ)h=0), so at those clocks the normalized autocorrelation is ±1 on its single nonzero radical lag and zero at all other nonzero lags. Inversion gives exactly 0 or 2/N at every output, with half the outputs each.

Hence X_k^+ has all four modes and precisely odd quarter IUM clocks / Borel laws supported there. X_k^− has none of the four modes; an exact Borel law would be forced onto identical nonuniform profiles. The compact period orbit and its compact convex hull imply approximate existence iff exact existence under the respective point/random timing mode (zero time can be reproduced at a positive period). This proves a full classification of the stated ordinary single-edge class, using the established cubelike Gram method, and yields explicit opposite witnesses at identical N and degree.

## 3. Full local scaling of the coupled families, not just entropy robustness

By (1) with H={0,c}, the previous positive Rényi spectrum D_α is unchanged on either family (difference in entropies ≤log2, uniformly in k). We now prove a **relative probability** bound to transfer the full pointwise exponent and Hausdorff spectrum, a substantially stronger conclusion than entropy stability.

Write P_k(y) for the origin Cesàro probability in X_k. Let Q_k^c(y) be the Cesàro probability in X_k+c and R_k^c=(P_k(y)+P_k(y+c))/2. The original projector for level v=s3^a−1, a=number of 00 spectral digits, s∈{±1}, splits under the translation into two orthogonal projectors E_{v,ε}=(I+εT_c)E_v/2. If each pair (v,ε) were dephased separately, the resulting probability would be R_k^c by the parallelogram identity. The actual new energy is v+ε. Different pairs can collide only if their old spectral products s3^a differ by 2. For a≥2 this is impossible: magnitudes ≥9, the next lower power is at most one third, and all differences between distinct higher magnitudes exceed 2. Therefore all collisions involve only a=0,1. At most two fine sectors merge at one new energy. Their squared-amplitude correction has absolute value bounded by the sum of the two original squares. Denote the original probability contribution from a=0,1 by P_{k,lo}(y). Then
```
|Q_k^c(y)−R_k^c(y)| ≤ [P_{k,lo}(y)+P_{k,lo}(y+c)]/2.        (2)
```
We prove a **uniform relative** version (not just a total mass estimate). In Walsh coordinates, write the polynomial coefficients L_a(y) of ∏_i(z+L(y_i)) with L=(3,−1,−1,−1), and M_a(y) of ∏_i(z+M(y_i)) with M=(1,1,1,−3). As proved earlier,
```
P_k(y)= (Σ_a L_a(y)^2+M_a(y)^2)/(2·16^k).
```
The contribution P_{k,lo} is the same restricted to a=0,1. Since the absolute constant factors are 1 or3, |L₁|≤k|L₀| and similarly M. On the arc cosθ∈[1/4,3/8] the squared ratios |e^{iθ}+3|²/9 and |e^{iθ}−1|² are both at least 5/4. For M use the opposite cosine interval where |e^{iθ}−3|²/9 and |e^{iθ}+1|² are similarly bounded. Let δ>0 be the normalized Haar mass of either fixed arc. Parseval yields ΣL_a²≥δ(5/4)^k L₀², similarly M. Hence uniformly over every output
```
P_{k,lo}(y) ≤ ε_k P_k(y),    ε_k=δ^{-1}(1+k²)(4/5)^k,
(1−ε_k) R_k^c(y) ≤ Q_k^c(y) ≤ (1+ε_k) R_k^c(y).             (3)
```
Small depths may have ε_k>1, harmless; the asymptotic estimate is uniform. This proof works for **any single new generating shift** c, not only the two examples.

For c_+, the previous exact common-phase mixture is invariant under simultaneous exchange of 00 and 11 in every factor (and exchange of the two other symbols), so R_k^{c_+}=P_k exactly. Thus the new graph's entire average probability matrix has uniformly vanishing relative error compared with X_k, even though its ordinary graph adjacency has changed. Indeed the new eigenvalue is s(3^a+(−1)^{k−a})−1, so even the old spectral groups are unchanged except for low-level mergers.

For c_−, by that same invariance P_k(y+c_−)=P_k(y+d) with d supported on only the last digit (10). A single digit change can increase or decrease the number of distinguished symbols in either mixture component by at most one. For that component put
```
I_{a,b}= E[(1−3u/4)^a (u/4)^b],  a+b=k,
u=sin²(θ/2) with arcsine law on [0,1].
```
For b≥1, I_{a+1,b−1}/I_{a,b}=4 E_*[(1−3u/4)/u], where E_* weights the arcsine law by (1−3u/4)^a u^b. Put A=1−3u/4. Integrating the derivative of u^{b−1/2}(1−u)^{1/2}A^a, whose boundary terms vanish, gives
```
(b−1/2)(E_*[1/u]−1)=1/2+(3a/4)E_*[(1−u)/A]≤1/2+3a/4.
```
So the ratio is ≤8+6k. It is ≥1 since A≥u/4. Reversing the change or leaving the distinguished count unchanged gives the same upper bound in either direction. This applies to each positive component and hence to their mixture:
```
P_k(y+d) ≤ (8+6k) P_k(y).
```
Since R_k^{c_−}≥P_k/2, (3) implies uniform upper/lower comparison by polynomial factors. Therefore for both coupled graph sequences
```
sup_y | log Q_k^c(y)−log P_k(y) | = O(log k).
```
For c_+ the stronger relative O(k²(4/5)^k) holds. Every infinite sequence whose cylinder local dimension is defined for the original measure has the **same pointwise scaling exponent** for the actual perturbed finite marginals along prefixes, and conversely. The weak cylinder limit is also identical to the preceding common-phase measure: for fixed prefix length ℓ, c_− changes the one exceptional digit only at the last factor k>ℓ after using c_+ translation invariance, so R_k^c and P_k have exactly the same prefix marginal there; (3) finishes. We do not assert exact projective consistency of Q_k^c at all finite levels. The limiting probability measure and the actual local scaling exponents thus both have the full singularity spectrum
```
f(a)=a (0≤a≤1),  D_α=1 (0<α<1),
D₁=(4log2−(5/4)log3−1/2)/log4≈0.648724676827, D_α=0 (α>1).
```
The symbolic product-coordinate metric is the one defined in the preceding note; it is not graph shortest-path geometry. The normalized entropy dimension follows also from (1), independent of this pointwise proof.

## 4. Observable contrasts that survive the large-system limit

Write U_k uniform and δ(P)=1−TV(P,U_k)=Σ_y min(P(y),1/N). For an equal mixture of P and any translation of it, concavity of min gives δ(R)≥δ(P), and min((a+b)/2,u)≤min(a,u)+min(b,u) gives δ(R)≤2δ(P). The uniformly vanishing relative error in (3) changes δ by at most a vanishing relative factor (or exponentially small TV). Thus the earlier C4 bound c₁ k^{-1/4}≤δ(P_k)≤c₂(log k/k)^{1/4} holds up to constants for both families, giving the same sharp logarithmic TV-deficit exponent −1/4.

Return at y=0: previously P_k(0)~(3πk)^−1/2. The even family has the same asymptotic by (3). For the odd family, in P_k(d) the dominant distinguished-00 phase component contains k−1 factors A=(5+3cosθ)/8 and one B=(1−cosθ)/8 rather than k factors A. The other phase component is O(4^−k), and Laplace expansion around θ=0 uses A=1−3θ²/16+O(θ⁴), B=θ²/16+O(θ⁴); the integral ratio is ~1/(6k). Hence
```
Q_k^{c_+}(0) ~ 1/√(3πk),       Q_k^{c_−}(0) ~ 1/(2√(3πk)).
```
These are genuine calibrated physical predictions for conventional infinite-time observation averages, not a claim of robustness under arbitrary environmental decoherence, waiting-time budget, or noncommuting disorder. The original and even graphs mix instantaneously, the odd graph never mixes in any mode, **despite the same full probability multifractal spectrum**. This establishes that the scaling exponents cannot by themselves determine uniform-mixing feasibility. The coarse readout and structural clock exclusion are distinct observables.

## 5. Exact checks and figures
`node check.mjs > check.log` computes actual unweighted adjacency spectra via Walsh transforms, verifies the single-edge eigenvalue changes and full exact Cesàro probability numerators, exact quarter-clock probability coefficients in Q(√2), coarse probability marginals at the clock and over long-time averages, and low-sector collision inequality. Depths k=2,...,8 (87,376 output displacements per family), two coupled families; each proof uses formulas, not these finite tests. Also 21 nontrivial subgroup-coupling controls compare every exact coset mass at t=π/4 and Cesàro. Direct type-coefficient formula cross-checked against the full Walsh readout at every output through depth 8; the corresponding type-sum probability numerators and normalizations are exact through k=200, without allocating 4^200 vertices. Entropy/TV in the output figures use floating-point operations on those exact numerators only. `node plot.mjs` gives the vector figures:
- [Actual adjacency, instantaneous vs Cesàro transition matrices](coupling-probability-panels.svg) (64 vertices; the two coupled graphs have degree 27).
- [Entropy and return scaling](coupling-scale.svg) (up to depth 200, shared analytic limits).

## 6. Attribution and scope
Credit the classical unitary commutation/coarse observation argument, standard Rényi grouping estimates, Godsil's average mixing formula [JCTA 2013](https://doi.org/10.1016/j.jcta.2013.05.006), and previous product-phase method, [Godsil–Zhan](https://doi.org/10.37236/6855), our [QWM-09](https://github.com/Quantum4242/hamming-cayley-uniform-mixing) cubelike/clock assets and [QWM-11](https://github.com/Quantum4242/four-cycle-strong-product-uniform-mixing). Earlier strong-product spectra base is credited to [Obata 2016](https://doi.org/10.4036/iis.2016.S.01); see the preceding [priority comparison](../strong-power-probability/PRIORITY-AND-SCOPE.md) for genuine prior quantum-carpet/fractal research. The additional practical contribution is the exact entropy robustness under commuting coarse couplings, uniform all-start failure of Cesàro mixing after arbitrary such subexponential-cell couplings, and a verified analytic pair of nonproduct graph families with rigorously the same full singularity spectrum but opposite four-mode uniform mixing. Initial focused literature checks do not establish exhaustive priority. The machine-checked scope is documented in the [certification map](../manuscript/CERTIFICATION-MAP.md). Independent human peer review is not established.

The explicit contrast consists of cubelike graphs (q=2); it does not solve the unrestricted nonlinear Godsil–Zhan Q2. The coarse-projection identity applies to every finite Abelian Cayley group and supplies a transferable structural tool.
