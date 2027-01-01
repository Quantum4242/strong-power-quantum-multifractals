import FractalWindowKernel

/-! The finite-window pure-state purity is the expectation of a scalar
characteristic kernel of the product of two independent energy gaps.
Quantitative slow/fast/shell control applies to any probability timing
measure. The uniform timing law has explicit inverse-frequency errors. -/
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalFiniteInfo
open FractalCesaro FractalPurity FractalWindowKernel
set_option maxHeartbeats 1000000
variable {S R : Type*} [Fintype S] [Fintype R]

abbrev GapQuad (S R : Type*) := (S × S) × (R × R)
def qMass (a:S→ℂ) (b:R→ℂ) (x:GapQuad S R) : ℝ :=
  (Complex.normSq (a x.1.1)*Complex.normSq (a x.1.2)) *
    (Complex.normSq (b x.2.1)*Complex.normSq (b x.2.2))
def qGap (E:S→ℝ) (F:R→ℝ) (x:GapQuad S R) : ℝ :=
  (E x.1.1-E x.1.2)*(F x.2.1-F x.2.2)

lemma qMass_nonneg (a:S→ℂ) (b:R→ℂ) (x:GapQuad S R) : 0≤qMass a b x := by
  exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

lemma qMass_sum (a:S→ℂ) (b:R→ℂ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ i,Complex.normSq (b i)=1) :
    ∑ x,qMass a b x=1 := by
  simp only [qMass,Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum,hb,mul_one]
  rw [hb]
  simp_rw [mul_one,←Finset.mul_sum,ha,mul_one]
  exact ha

lemma purity_quad (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ) :
    purity E F a b t=∑ x:GapQuad S R,(qMass a b x:ℂ)*phase (qGap E F x) t := by
  rw [purity_expansion]
  simp only [qMass,qGap,Fintype.sum_prod_type,Complex.ofReal_mul]
  simp only [weights,Complex.mul_conj]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro i' _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro j' _
  ring

/-- The characteristic kernel of an actual probability timing measure. -/
def timingChar (ν:Measure ℝ) (u:ℝ) : ℂ := ∫ v, phase u v ∂ν
def observedPurity (ν:Measure ℝ) (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (T:ℝ) : ℂ :=
  ∫ v, purity E F a b (T*v) ∂ν

lemma timingChar_norm_le (ν:Measure ℝ) [IsProbabilityMeasure ν] (u:ℝ) :
    ‖timingChar ν u‖≤1 := by
  unfold timingChar
  simpa using (norm_integral_le_of_norm_le_const (μ:=ν)
    (f:=phase u) (C:=1) (Eventually.of_forall fun v=>le_of_eq (phase_norm u v)))

lemma timingChar_zero (ν:Measure ℝ) [IsProbabilityMeasure ν] :
    timingChar ν 0=1 := by simp [timingChar,phase]

lemma phase_scale (u T v:ℝ) : phase u (T*v)=phase (T*u) v := by
  unfold phase
  push_cast
  congr 1
  ring

lemma timing_integrable (ν:Measure ℝ) [IsProbabilityMeasure ν] (u:ℝ) :
    Integrable (phase u) ν :=
  Integrable.of_bound (continuous_phase u).aestronglyMeasurable 1
    (Eventually.of_forall fun v=>le_of_eq (phase_norm u v))

theorem observedPurity_quad (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (T:ℝ) :
    observedPurity ν E F a b T=
      ∑ x:GapQuad S R,(qMass a b x:ℂ)*timingChar ν (T*qGap E F x) := by
  unfold observedPurity timingChar
  simp_rw [purity_quad, phase_scale]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro x _
    rw [integral_const_mul]
  · intro x _
    exact (timing_integrable ν _).const_mul _

/-- Uniform finite-window endpoint, with the exact previous averaging
kernel, using no independence assumption on quantum phases. -/
theorem uniformPurity_quad (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (T:ℝ) :
    avg (purity E F a b) T=
      ∑ x:GapQuad S R,(qMass a b x:ℂ)*avg (phase (qGap E F x)) T := by
  have hfun : purity E F a b =
      fun t=>∑ x:GapQuad S R,(qMass a b x:ℂ)*phase (qGap E F x) t :=
    funext (purity_quad E F a b)
  rw [hfun,avg_sum]
  · simp_rw [avg_constMul]
  · intro x
    exact continuous_const.mul (continuous_phase _)

section KernelEstimate
variable {X:Type*} [Fintype X]
def lawMass (w:X→ℝ) (P:X→Prop) [DecidablePred P] : ℝ := ∑ i,if P i then w i else 0

lemma lawMass_nonneg (w:X→ℝ) (P:X→Prop) [DecidablePred P] (hw:∀ i,0≤w i) :
    0≤lawMass w P := sum_nonneg fun i _=>by split <;> first | exact hw i | exact le_rfl

lemma lawMass_mono (w:X→ℝ) (P Q:X→Prop) [DecidablePred P] [DecidablePred Q]
    (hw:∀ i,0≤w i) (h:∀ i,P i→Q i) : lawMass w P≤lawMass w Q := by
  apply sum_le_sum
  intro i _
  by_cases hi:P i
  · simp [lawMass,hi,h i hi]
  · by_cases hj:Q i <;> simp [hi,hj,hw]

lemma lawMass_le_one (w:X→ℝ) (P:X→Prop) [DecidablePred P]
    (hw:∀ i,0≤w i) (hs:∑ i,w i=1) : lawMass w P≤1 := by
  rw [←hs]
  exact sum_le_sum fun i _=>by split <;> simp [hw]

/-- General characteristic-kernel threshold estimate, including exact
zero-gap terms on the slow side. The shell is the *only* remainder
not controlled by the supplied near-zero and large-argument bounds. -/
theorem threshold_kernel (w g:X→ℝ) (K:ℝ→ℂ) (u v δ η:ℝ)
    (hw:∀ i,0≤w i) (hs:∑ i,w i=1) (huv:u<v)
    (hδ:0≤δ) (hη:0≤η)
    (hbounded:∀ x,‖K x‖≤1)
    (hslow:∀ i,|g i|≤u→‖K (g i)-1‖≤δ)
    (hfast:∀ i,v≤|g i|→‖K (g i)‖≤η) :
    ‖(∑ i,(w i:ℂ)*K (g i)) -
      (lawMass w (fun i=>|g i|≤u):ℂ)‖
    ≤ max δ η + lawMass w (fun i=>u < |g i| ∧ |g i|<v) := by
  let C:=max δ η
  have hC:0≤C:=le_trans hδ (le_max_left _ _)
  have hpoint (i:X) :
      ‖(w i:ℂ)*K (g i) - (if |g i|≤u then (w i:ℂ) else 0)‖ ≤
      w i*C+(if u < |g i| ∧ |g i|<v then w i else 0) := by
    by_cases h:|g i|≤u
    · rw [if_pos h,←mul_sub_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i)]
      have hn:¬(u < |g i| ∧ |g i|<v):=fun q=>not_lt_of_ge h q.1
      rw [if_neg hn,add_zero]
      exact mul_le_mul_of_nonneg_left ((hslow i h).trans (le_max_left _ _)) (hw i)
    · rw [if_neg h,sub_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i)]
      by_cases hf:v≤|g i|
      · rw [if_neg (fun q=>not_lt_of_ge hf q.2),add_zero]
        exact mul_le_mul_of_nonneg_left ((hfast i hf).trans (le_max_right _ _)) (hw i)
      · rw [if_pos ⟨lt_of_not_ge h,lt_of_not_ge hf⟩]
        exact (mul_le_mul_of_nonneg_left (hbounded _) (hw i)).trans (by nlinarith [mul_nonneg (hw i) hC])
  unfold lawMass
  rw [Complex.ofReal_sum,←Finset.sum_sub_distrib]
  have hcast (i:X) : ((if |g i|≤u then w i else 0:ℝ):ℂ) =
      (if |g i|≤u then (w i:ℂ) else 0) := by split_ifs <;> simp
  simp_rw [hcast]
  calc
    _≤∑ i,‖(w i:ℂ)*K (g i)-(if |g i|≤u then (w i:ℂ) else 0)‖ :=
      norm_sum_le _ _
    _≤∑ i,(w i*C+(if u < |g i| ∧ |g i|<v then w i else 0)) :=
      sum_le_sum fun i _=>hpoint i
    _= _ := by rw [sum_add_distrib,←Finset.sum_mul,hs,one_mul]

end KernelEstimate

theorem observedPurity_threshold (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (T u v δ η:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ i,Complex.normSq (b i)=1)
    (huv:u<v) (hδ:0≤δ) (hη:0≤η)
    (hslow:∀ x:ℝ,|x|≤u→‖timingChar ν x-1‖≤δ)
    (hfast:∀ x:ℝ,v≤|x|→‖timingChar ν x‖≤η) :
    ‖observedPurity ν E F a b T -
      (lawMass (qMass a b) (fun x=>|T*qGap E F x|≤u):ℂ)‖
    ≤ max δ η + lawMass (qMass a b) (fun x=>u < |T*qGap E F x| ∧ |T*qGap E F x|<v) := by
  rw [observedPurity_quad]
  exact threshold_kernel _ _ _ _ _ _ _ (qMass_nonneg a b) (qMass_sum a b ha hb) huv hδ hη
    (timingChar_norm_le ν) (fun _=>hslow _) (fun _=>hfast _)

/-- For a uniform positive time window, explicit quantitative errors
u and 2/v yield the crossover directly from the product-gap law. -/
theorem uniformPurity_threshold (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (T u v:ℝ) (hT:0<T) (hu:0≤u) (hv:0<v) (huv:u<v)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ i,Complex.normSq (b i)=1) :
    ‖avg (purity E F a b) T -
      (lawMass (qMass a b) (fun x=>T*|qGap E F x|≤u):ℂ)‖
    ≤ max u (2/v)+lawMass (qMass a b) (fun x=>u<T*|qGap E F x| ∧ T*|qGap E F x|<v) := by
  rw [uniformPurity_quad]
  have hpoint (x:GapQuad S R): |qGap E F x| ≤ |qGap E F x| := le_rfl
  have h:=threshold_kernel (qMass a b) (fun x=>T*qGap E F x)
    (fun g=>avg (phase (g/T)) T) u v u (2/v) (qMass_nonneg _ _) (qMass_sum _ _ ha hb)
    huv hu (by positivity) (fun _=>norm_filter_le_one _ _ hT)
    (fun x hx=>by
      rw [mul_div_cancel_left₀ _ hT.ne'] 
      exact (norm_filter_slow _ T hT).trans (by simpa [abs_mul,abs_of_pos hT] using hx))
    (fun x hx=>by
      rw [mul_div_cancel_left₀ _ hT.ne']
      have hne:qGap E F x≠0:=by
        intro he; simp [he] at hx; linarith
      exact (norm_filter_fast _ T hT hne).trans
        (div_le_div_of_nonneg_left (by norm_num) hv (by simpa [abs_mul,abs_of_pos hT] using hx)))
  simpa [mul_div_cancel_left₀ _ hT.ne',abs_mul,abs_of_pos hT] using h

#print axioms qMass_sum
#print axioms purity_quad
#print axioms observedPurity_quad
#print axioms uniformPurity_quad
#print axioms timingChar_norm_le
#print axioms threshold_kernel
#print axioms observedPurity_threshold
#print axioms uniformPurity_threshold
end FractalFiniteInfo
