import FractalFiniteInfoRenyiShannonSqueeze
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped ComplexOrder Matrix ComplexConjugate BigOperators Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy FractalPurity FractalCesaro FractalOverlap
variable {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,DecidableEq (S n)] [∀ n,Nonempty (S n)]
    [∀ n,Fintype (R n)] [∀ n,DecidableEq (R n)] [∀ n,Nonempty (R n)]

/-- The quantitative two-cut Shannon squeeze for arbitrary accuracy
of finite log-energy partitions; only the physical rectangle estimates,
partition masses, and measurability remain as input. -/
theorem shannon_probability_expectation_eventual (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:(n:ℕ) → S n→ℝ) (F:(n:ℕ) → R n→ℝ)
    (a:(n:ℕ) → S n→ℂ) (b:(n:ℕ) → R n→ℂ) (T:ℕ→ℝ)
    (d p C:ℝ) (hd:0≤d) (hp:0≤p) (hp1:p≤1) (hC:0≤C)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (hupper:∀ᶠ n in atTop,entropy (fun k=>Complex.normSq (a n k))≤d*Real.log (nreal n)+C)
    (hm:∀ n,Measurable (fun v=>pureEntropy (E n) (F n) (a n) (b n) (T n*v)))
    (hdata:∀ δ>0,∃ m l:ℕ,∃ f:(n:ℕ) → S n→Fin (m+1),∃ g:(n:ℕ) → R n→Fin (l+1),
      ∃ Fast Slow:(Fin (l+1)×Fin (m+1)) → Prop,
      (∀ᶠ n in atTop,∀ i,0<partMass (a n) (f n) i) ∧ (∀ᶠ n in atTop,∀ j,0<partMass (b n) (g n) j) ∧
      (∀ᶠ n in atTop,p-δ≤rectangleMass (a n) (b n) (f n) (g n) Fast ∧
        1-p-δ≤rectangleMass (a n) (b n) (f n) (g n) Slow) ∧
      Tendsto (fun n=>ν.real {v|¬
        ((∀ x, Fast x → (d-δ)*Real.log (nreal n)≤pureEntropy (E n) (F n)
            (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)) ∧
         (∀ x, Slow x → pureEntropy (E n) (F n)
            (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)≤δ*Real.log (nreal n)) ∧
         (∀ x:Fin (l+1)×Fin (m+1),pureEntropy (E n) (F n)
            (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)≤(d+δ)*Real.log (nreal n)))}) atTop (𝓝 0)):
    let H:=fun n v=>pureEntropy (E n) (F n) (a n) (b n) (T n*v)/Real.log (nreal n)
    TendstoInMeasure ν H atTop (fun _=>d*p) ∧ Tendsto (fun n=>∫ v,H n v ∂ν) atTop (𝓝 (d*p)):=by
  dsimp only
  let H:=fun n v=>pureEntropy (E n) (F n) (a n) (b n) (T n*v)/Real.log (nreal n)
  have hpos (n:ℕ) (v:ℝ):0≤H n v:=by
    let q:=(reduced_hermitian (E n) (F n) (a n) (b n) (T n*v)).eigenvalues
    have hq:∀ i,0≤q i:=Matrix.eigenvalues_self_mul_conjTranspose_nonneg _
    have hsum:∑ i,q i=1:=pure_eigen_sum _ _ _ _ _ (ha n) (hb n)
    exact div_nonneg (entropy_nonneg q hq (fun i=>hsum ▸ single_le_sum (fun j _=>hq j) (mem_univ i))) (logDepth_pos n).le
  have hup:∀ᶠ n in atTop,∀ v,H n v≤d+C/Real.log (nreal n):=by
    filter_upwards [hupper] with n hn
    intro v
    dsimp [H]
    apply (div_le_iff₀ (logDepth_pos n)).2
    calc
      _ ≤ _ :=(actual_entropy_bounds _ _ _ _ _ (ha n) (hb n)).2
      _ ≤ _ :=hn.trans_eq (by field_simp [(logDepth_pos n).ne'])
  have hP:TendstoInMeasure ν H atTop (fun _=>d*p):=by
    apply tendstoInMeasure_iff_measureReal_norm.2
    intro ε hε
    let δ:=ε/(4*(d+2))
    have hδ:0<δ:=by dsimp [δ]; positivity
    have hδeq:δ*(d+2)=ε/4:=by dsimp [δ]; field_simp
    obtain ⟨m,l,f,g,Fast,Slow,hf,hg,hMass,hBad⟩:=hdata δ hδ
    let flag:=Real.log (m+1:ℕ)+Real.log (l+1:ℕ)
    have hflag:∀ᶠ n in atTop,flag/Real.log (nreal n)<δ:=
      (logDepth_div_const flag).eventually (eventually_lt_nhds hδ)
    let Bad:=fun n=>{v:ℝ|¬
        ((∀ x, Fast x → (d-δ)*Real.log (nreal n)≤pureEntropy (E n) (F n)
            (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)) ∧
         (∀ x, Slow x → pureEntropy (E n) (F n)
            (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)≤δ*Real.log (nreal n)) ∧
         (∀ x:Fin (l+1)×Fin (m+1),pureEntropy (E n) (F n)
            (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)≤(d+δ)*Real.log (nreal n)))}
    apply squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) _ hBad
    filter_upwards [hMass,hflag,hf,hg] with n hnM hnF hnf hng
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro v hv
    by_contra hnot
    have hGood : (∀ x, Fast x → (d-δ)*Real.log (nreal n)≤pureEntropy (E n) (F n)
            (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)) ∧
         (∀ x, Slow x → pureEntropy (E n) (F n)
            (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)≤δ*Real.log (nreal n)) ∧
         (∀ x:Fin (l+1)×Fin (m+1),pureEntropy (E n) (F n)
            (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)≤(d+δ)*Real.log (nreal n)) :=not_not.mp hnot
    let M:=rectangleMass (a n) (b n) (f n) (g n) Fast
    let N:=rectangleMass (a n) (b n) (f n) (g n) Slow
    have hM:0≤M ∧ M≤1:=by
      unfold M rectangleMass
      constructor
      · exact sum_nonneg fun x _=>ite_nonneg (rectangleWeight_nonneg _ _ _ _ _) le_rfl
      · rw [←rectangleWeight_sum (a n) (b n) (f n) (g n) (ha n) (hb n)]
        apply sum_le_sum
        intro x _
        split_ifs
        · exact le_rfl
        · exact rectangleWeight_nonneg _ _ _ _ _
    have hN:0≤N ∧ N≤1:=by
      unfold N rectangleMass
      constructor
      · exact sum_nonneg fun x _=>ite_nonneg (rectangleWeight_nonneg _ _ _ _ _) le_rfl
      · rw [←rectangleWeight_sum (a n) (b n) (f n) (g n) (ha n) (hb n)]
        apply sum_le_sum
        intro x _
        split_ifs
        · exact le_rfl
        · exact rectangleWeight_nonneg _ _ _ _ _
    have hS:=pureEntropy_weight_bounds (E n) (F n) (a n) (b n) (T n*v)
      ((d-δ)*Real.log (nreal n)) ((d+δ)*Real.log (nreal n)) (δ*Real.log (nreal n)) (f n) (g n)
      (ha n) (hb n) hnf hng Fast Slow hGood.1 hGood.2.1 hGood.2.2
    have hFl : entropy (partMass (a n) (f n))+entropy (partMass (b n) (g n))≤flag:=by
      unfold flag
      apply add_le_add
      · simpa only [Fintype.card_fin] using entropy_le_log_card _ (partMass_nonneg (a n) (f n)) ((partMass_sum _ _).trans (ha n))
      · simpa only [Fintype.card_fin] using entropy_le_log_card _ (partMass_nonneg (b n) (g n)) ((partMass_sum _ _).trans (hb n))
    have hl : M*(d-δ)≤H n v:=by
      apply (le_div_iff₀ (logDepth_pos n)).2
      exact (by simpa only [M,mul_assoc] using hS.1)
    have hu : H n v≤flag/Real.log (nreal n)+N*δ+(1-N)*(d+δ):=by
      apply (div_le_iff₀ (logDepth_pos n)).2
      have hx : pureEntropy (E n) (F n) (a n) (b n) (T n*v)≤flag+N*(δ*Real.log (nreal n))+(1-N)*((d+δ)*Real.log (nreal n)):=by
        change pureEntropy (E n) (F n) (a n) (b n) (T n*v)≤flag+rectangleMass (a n) (b n) (f n) (g n) Slow*(δ*Real.log (nreal n))+(1-rectangleMass (a n) (b n) (f n) (g n) Slow)*((d+δ)*Real.log (nreal n))
        exact hS.2.trans (by gcongr)
      have hEq:(flag/Real.log (nreal n)+N*δ+(1-N)*(d+δ))*Real.log (nreal n)=
          flag+N*(δ*Real.log (nreal n))+(1-N)*((d+δ)*Real.log (nreal n)):=by
        field_simp [(logDepth_pos n).ne']
      rw [hEq]
      exact hx
    have hm₁ := mul_le_mul_of_nonneg_right (show p-δ≤M from hnM.1) hd
    have hm₂ := mul_le_mul_of_nonneg_right (show 1-p-δ≤N from hnM.2) hd
    have hm₃ := mul_le_mul_of_nonneg_right hM.2 hδ.le
    have hlo : d*p-ε<H n v:=by nlinarith
    have hhi : H n v<d*p+ε:=by nlinarith
    change ε≤‖H n v-d*p‖ at hv
    rw [Real.norm_eq_abs] at hv
    exact not_lt_of_ge hv (abs_lt.2 ⟨by linarith,by linarith⟩)
  refine ⟨hP,?_⟩
  apply bounded_probability_expectation ν H (d*p) (d+1) (fun n=>(hm n).div_const _)
  · filter_upwards [hup,(logDepth_div_const C).eventually (eventually_lt_nhds zero_lt_one)] with n hn hC'
    intro v
    exact abs_le.2 ⟨by nlinarith [hpos n v,mul_le_mul_of_nonneg_left hp1 hd],
      by nlinarith [hn v,mul_nonneg hd hp]⟩
  · exact hP
#print axioms shannon_probability_expectation_eventual
end FractalFiniteInfoEntropy
