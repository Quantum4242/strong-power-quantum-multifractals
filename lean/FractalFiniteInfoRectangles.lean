import FractalFiniteInfoEndToEnd

/-! Quantitative finite-window estimates for fast rectangular spectral
blocks and slow coherent product blocks, valid for the actual projected
pure states. The normalized block weights are arbitrary finite laws. -/
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped Topology Matrix ComplexConjugate
namespace FractalFiniteInfo
open FractalCesaro FractalPurity FractalWindowKernel
set_option maxHeartbeats 1000000
variable {S R:Type*} [Fintype S] [Fintype R]

theorem purity_zero_kernel_bound (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (K:ℝ→ℂ) (η:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ i,Complex.normSq (b i)=1)
    (hη:0≤η) (hK0:K 0=1) (hK:∀ x:GapQuad S R,qGap E F x≠0→‖K (qGap E F x)‖≤η) :
    ‖(∑ x:GapQuad S R,(qMass a b x:ℂ)*K (qGap E F x))-
      ((collisionProb E a+collisionProb F b-collisionProb E a*collisionProb F b:ℝ):ℂ)‖ ≤ η := by
  rw [←zero_gap_mass E F a b ha hb,lawMass,Complex.ofReal_sum,←sum_sub_distrib]
  have hcast (x:GapQuad S R) :
      ((if qGap E F x=0 then qMass a b x else 0:ℝ):ℂ) =
      if qGap E F x=0 then (qMass a b x:ℂ) else 0 := by split_ifs <;> simp
  simp_rw [hcast]
  apply (norm_sum_le _ _).trans
  calc
    _≤∑ x:GapQuad S R,qMass a b x*η := by
      apply sum_le_sum
      intro x _
      by_cases h:qGap E F x=0
      · simp [h,hK0,mul_nonneg (qMass_nonneg _ _ _) hη]
      · rw [if_neg h,sub_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg (qMass_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (hK x h) (qMass_nonneg _ _ _)
    _=η := by rw [←sum_mul,qMass_sum a b ha hb,one_mul]

theorem fast_rectangle_uniform (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (T dA dB:ℝ) (hT:0<T) (hA:0<dA) (hB:0<dB)
    (hgapA:∀ i j,E i≠E j→dA≤|E i-E j|)
    (hgapB:∀ i j,F i≠F j→dB≤|F i-F j|)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ i,Complex.normSq (b i)=1) :
    ‖avg (purity E F a b) T -
      ((collisionProb E a+collisionProb F b-collisionProb E a*collisionProb F b:ℝ):ℂ)‖
      ≤ 2/(T*dA*dB) := by
  rw [uniformPurity_quad]
  refine purity_zero_kernel_bound E F a b (fun g=>avg (phase g) T) (2/(T*dA*dB)) ha hb (by positivity) (filter_zero T hT) ?_
  intro x hx
  have hn := not_or.mp (mt (zero_gap_iff E F x).mpr hx)
  apply (norm_filter_fast _ T hT hx).trans
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [qGap,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hgapA _ _ hn.1) (hgapB _ _ hn.2) hB.le (abs_nonneg _)) hT.le

theorem fast_rectangle_law (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (T dA dB v η:ℝ)
    (hT:0<T) (hA:0<dA) (hB:0<dB) (hη:0≤η) (hv:v≤T*dA*dB)
    (hgapA:∀ i j,E i≠E j→dA≤|E i-E j|)
    (hgapB:∀ i j,F i≠F j→dB≤|F i-F j|)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ i,Complex.normSq (b i)=1)
    (hK:∀ x,v≤|x|→‖timingChar ν x‖≤η) :
    ‖observedPurity ν E F a b T-
      ((collisionProb E a+collisionProb F b-collisionProb E a*collisionProb F b:ℝ):ℂ)‖≤η := by
  rw [observedPurity_quad]
  apply purity_zero_kernel_bound E F a b (fun g=>timingChar ν (T*g)) η ha hb hη
  · simp [timingChar_zero]
  · intro x hx
    have hn := not_or.mp (mt (zero_gap_iff E F x).mpr hx)
    apply hK
    rw [abs_mul,abs_of_pos hT,qGap,abs_mul]
    apply hv.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hgapA _ _ hn.1) (hgapB _ _ hn.2) hB.le (abs_nonneg _)) hT.le

/-- Coefficient-matrix distance from the normalized coherent product,
when every rectangular product frequency has small physical phase. -/
theorem slow_rectangle_distance (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t δ:ℝ)
    (hδ:0≤δ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ i,Complex.normSq (b i)=1)
    (hslow:∀ i j, |E i*F j*t|≤δ) :
    (∑ i,∑ j,Complex.normSq (coeffMat E F a b t i j-a i*b j))≤δ^2 := by
  have hpoint (i:S) (j:R) :
      Complex.normSq (coeffMat E F a b t i j-a i*b j) ≤
      Complex.normSq (a i)*Complex.normSq (b j)*δ^2 := by
    unfold coeffMat
    rw [←mul_sub_one,Complex.normSq_mul,Complex.normSq_mul]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    rw [←Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((phase_sub_one_le _ _).trans (hslow i j)) _
  apply (sum_le_sum fun i _=>sum_le_sum fun j _=>hpoint i j).trans
  simp_rw [←sum_mul,←mul_sum,hb,mul_one]
  rw [ha,one_mul]

/-- The squared overlap with the original product state is bounded
from below by (1-δ)^2 for δ≤1. This is the explicit witness for a
large Schmidt probability in a slow block. -/
def productOverlap (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ) : ℂ :=
  ∑ i,∑ j, (Complex.normSq (a i)*Complex.normSq (b j):ℝ)*phase (E i*F j) t

theorem slow_rectangle_overlap (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t δ:ℝ)
    (hδ:0≤δ) (hδ':δ≤1)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ i,Complex.normSq (b i)=1)
    (hslow:∀ i j, |E i*F j*t|≤δ) :
    (1-δ)^2≤Complex.normSq (productOverlap E F a b t) := by
  have hm: (∑ i,∑ j,(Complex.normSq (a i)*Complex.normSq (b j):ℝ))=1 := by
    simp_rw [←mul_sum,hb,mul_one]
    exact ha
  have hdiff: productOverlap E F a b t-1 =
      ∑ i,∑ j,(Complex.normSq (a i)*Complex.normSq (b j):ℝ)*(phase (E i*F j) t-1) := by
    unfold productOverlap
    simp_rw [mul_sub,mul_one,sum_sub_distrib]
    have hmC : (∑ i,∑ j,(Complex.normSq (a i)*Complex.normSq (b j):ℝ):ℂ)=1 := by
      exact_mod_cast hm
    rw [hmC]
  have hbnd:‖productOverlap E F a b t-1‖≤δ := by
    rw [hdiff]
    calc
      _≤∑ i,‖∑ j,(Complex.normSq (a i)*Complex.normSq (b j):ℝ)*(phase (E i*F j) t-1)‖:=norm_sum_le _ _
      _≤∑ i,∑ j,‖(Complex.normSq (a i)*Complex.normSq (b j):ℝ)*(phase (E i*F j) t-1)‖ :=
        sum_le_sum fun i _=>norm_sum_le _ _
      _≤∑ i,∑ j,(Complex.normSq (a i)*Complex.normSq (b j):ℝ)*δ := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
        exact mul_le_mul_of_nonneg_left ((phase_sub_one_le _ _).trans (hslow i j))
          (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      _=δ := by simp_rw [←sum_mul]; rw [hm,one_mul]
  have hl:1-δ≤‖productOverlap E F a b t‖ := by
    have h := norm_sub_norm_le (1:ℂ) (productOverlap E F a b t)
    rw [norm_sub_rev,norm_one] at h
    linarith
  rw [←Complex.sq_norm]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hδ') hl 2

#print axioms purity_zero_kernel_bound
#print axioms fast_rectangle_uniform
#print axioms fast_rectangle_law
#print axioms slow_rectangle_distance
#print axioms slow_rectangle_overlap
end FractalFiniteInfo
