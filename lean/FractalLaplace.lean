import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Laplace limit on a full fundamental cube, including dimension zero. -/
noncomputable section
open MeasureTheory Filter Real Finset
open scoped Topology
namespace FractalLaplace
abbrev Space (r : ℕ) := Fin r → ℝ
variable {r : ℕ}
def cube (r : ℕ) := Metric.closedBall (0 : Space r) π
def lengthSq (x : Space r) := ∑ j, x j ^ 2
lemma lengthSq_smul (x : Space r) (t : ℝ) :
    lengthSq (t • x) = t^2 * lengthSq x := by
  simp [lengthSq, Pi.smul_apply, mul_pow, mul_sum]

/-- Compactify the punctured cube by retaining the direction at radius zero.
A continuous lower envelope is positive on this compact space. -/
theorem coercive (K Q F : Space r → ℝ) (hK : Continuous K)
    (hQ : Continuous Q) (hF : Continuous F) (hq : ∀ x, x ≠ 0 → 0 < Q x)
    (hp : ∀ x ∈ cube r, x ≠ 0 → K x < 1) (h0 : K 0 ≤ 1)
    (he : ∀ x t, |1 - K (t • x) - Q x*t^2| ≤ F x*t^4) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ cube r, c * lengthSq x ≤ 1 - K x := by
  let B := Metric.sphere (0 : Space r) 1 ×ˢ Set.Icc (0:ℝ) π
  let g : Space r × ℝ → ℝ := fun z =>
    max (Q z.1 - F z.1*z.2^2) ((1 - K (z.2 • z.1))/π^2) / (1 + lengthSq z.1)
  have hg : Continuous g := by
    unfold g lengthSq
    fun_prop (disch := intros; positivity)
  have hpos : ∀ z ∈ B, 0 < g z := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    have hn : x ≠ 0 := by intro hh; simp [hh] at hx1
    apply div_pos _ (by unfold lengthSq; positivity)
    change t ∈ Set.Icc (0:ℝ) π at ht
    rcases eq_or_lt_of_le ht.1 with h|h
    · apply lt_max_of_lt_left
      simp [←h, hq x hn]
    · apply lt_max_of_lt_right
      have hm : t • x ∈ cube r := by
        simpa [cube, Metric.mem_closedBall, norm_smul, hx1, abs_of_pos h] using ht.2
      exact div_pos (sub_pos.mpr (hp _ hm (smul_ne_zero h.ne' hn))) (by positivity)
  obtain ⟨c,hc,hl⟩ := ((isCompact_sphere (0 : Space r) 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := π))).exists_forall_le' hg.continuousOn hpos
  refine ⟨c,hc,fun x hx => ?_⟩
  by_cases h : x = 0
  · simpa [h,lengthSq] using sub_nonneg.mpr h0
  let t := ‖x‖
  let y := t⁻¹ • x
  have ht : 0 < t := norm_pos_iff.mpr h
  have hπ : t ≤ π := by simpa [cube,Metric.mem_closedBall] using hx
  have hy : ‖y‖ = 1 := by
    rw [show y = t⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < t⁻¹)]
    exact inv_mul_cancel₀ ht.ne'
  have hyx : t • y = x := smul_inv_smul₀ ht.ne' _
  have hl' := hl (y,t) ⟨by simpa [Metric.mem_sphere],ht.le,hπ⟩
  change c ≤ max (Q y-F y*t^2) ((1-K (t • y))/π^2) / (1+lengthSq y) at hl'
  have hm := (le_div_iff₀ (by unfold lengthSq; positivity : 0 < 1+lengthSq y)).mp hl'
  rw [←hyx,lengthSq_smul,mul_left_comm]
  have hm' : c*lengthSq y ≤ max (Q y-F y*t^2) ((1-K (t • y))/π^2) := by linarith
  rcases le_max_iff.mp hm' with hh|hh
  · have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg t)
    nlinarith only [hh', (abs_le.mp (he y t)).1]
  · have hh' := (le_div_iff₀ (by positivity : 0 < π^2)).mp hh
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hπ 2)
      (by unfold lengthSq; positivity)) hh'

theorem scaled_point (k : ℝ → ℝ) (q f : ℝ)
    (he : ∀ t, |1 - k t - q*t^2| ≤ f*t^4) :
    Tendsto (fun n : ℕ => k (√(n:ℝ))⁻¹ ^ n) atTop (𝓝 (exp (-q))) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ) * (k (√(n:ℝ))⁻¹ - 1)) atTop (𝓝 (-q)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)) (a:=f))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have e := he (√(n:ℝ))⁻¹
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,inv_pow,Real.sq_sqrt hn'.le] at e
    rw [Real.norm_eq_abs,show (n:ℝ)*(k (√(n:ℝ))⁻¹ - 1) - -q =
      -((n:ℝ)*(1 - k (√(n:ℝ))⁻¹ - q*(n:ℝ)⁻¹)) by field_simp; ring,
      abs_neg,abs_mul,abs_of_pos hn']
    exact (mul_le_mul_of_nonneg_left e hn'.le).trans_eq (by field_simp)
  simpa only [add_sub_cancel] using
    Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n => k (√(n:ℝ))⁻¹ - 1) ht

theorem laplace (K Q F : Space r → ℝ) (hK : Continuous K)
    (hQ : Continuous Q) (hF : Continuous F) (hq : ∀ x, x ≠ 0 → 0 < Q x)
    (hp : ∀ x ∈ cube r, x ≠ 0 → K x < 1) (h0 : K 0 ≤ 1)
    (hn : ∀ x, 0 ≤ K x)
    (he : ∀ x t, |1 - K (t • x) - Q x*t^2| ≤ F x*t^4) :
    Tendsto (fun n : ℕ => √(n:ℝ)^r * ∫ x in cube r, K x ^ n)
      atTop (𝓝 (∫ x, exp (-Q x))) := by
  obtain ⟨c,hc,hb⟩ := coercive K Q F hK hQ hF hq hp h0 he
  let G := fun n : ℕ => (cube r).indicator (fun x => K x ^ n)
  let A := fun (n : ℕ) (x : Space r) => G n ((√(n:ℝ))⁻¹ • x)
  have hm : MeasurableSet (cube r) := measurableSet_closedBall
  have eq (n : ℕ) : (∫ x, A n x) = √(n:ℝ)^r * ∫ x in cube r, K x ^ n := by
    unfold A
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (G n) (Real.sqrt_nonneg _)]
    simp [G,integral_indicator hm,Space]
  simp_rw [← eq]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : Space r => exp (-c * lengthSq x))
  · apply Eventually.of_forall
    intro n
    have hu : Measurable (G n) := (hK.pow n).measurable.indicator hm
    have hv : Continuous (fun x : Space r => (√(n:ℝ))⁻¹ • x) := by fun_prop
    exact (hu.comp hv.measurable).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with n h
    have ht : 0 < (n:ℝ) := by exact_mod_cast h
    apply ae_of_all
    intro x
    let y := (√(n:ℝ))⁻¹ • x
    change ‖(cube r).indicator (fun x => K x ^ n) y‖ ≤ _
    by_cases hy : y ∈ cube r
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hn _) _)]
      have hh : K y ≤ exp (-c * lengthSq y) :=
        le_trans (by linarith [hb y hy]) (Real.add_one_le_exp _)
      refine (pow_le_pow_left₀ (hn _) hh n).trans_eq ?_
      rw [←Real.exp_nat_mul]
      congr 1
      unfold y
      rw [lengthSq_smul,inv_pow,Real.sq_sqrt ht.le]
      field_simp
    · rw [Set.indicator_of_notMem hy,norm_zero]
      exact (exp_pos _).le
  · simp only [lengthSq,Finset.mul_sum,Real.exp_sum]
    exact Integrable.fintype_prod (μ:=fun _ : Fin r => volume)
      (f:=fun _ x => exp (-c*x^2)) (fun _ => integrable_exp_neg_mul_sq hc)
  · apply ae_of_all
    intro x
    have hx : Tendsto (fun n : ℕ => (√(n:ℝ))⁻¹ • x) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop.smul_const x)
    refine (scaled_point (fun t => K (t • x)) (Q x) (F x) (he x)).congr' ?_
    filter_upwards [hx.eventually (Metric.closedBall_mem_nhds (0:Space r) pi_pos)] with n hn'
    exact (Set.indicator_of_mem (show (√(n:ℝ))⁻¹ • x ∈ cube r from hn') (fun y => K y ^ n)).symm

#print axioms coercive
#print axioms scaled_point
#print axioms laplace
end FractalLaplace
