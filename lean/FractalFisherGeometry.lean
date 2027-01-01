import FractalC4Relative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Exact Fisher small-ball geometry for the four-cycle phase curve.
The angular coordinate is translated so flatness occurs at the origin.
The two distinguished-coordinate components have identical Fisher radii. -/
noncomputable section
open Real Set Filter MeasureTheory Finset
open scoped Topology
namespace FractalFisher

def c4Law (j : Fin 4) (θ : ℝ) (y : Fin 4) : ℝ :=
  if y = j then (5 - 3 * cos θ)/8 else (1 + cos θ)/8

def fisherSq (p : Fin 4 → ℝ) : ℝ := ∑ i, 4 * (p i - 1/4)^2

def fisher (p : Fin 4 → ℝ) : ℝ := sqrt (fisherSq p)

theorem c4Law_nonneg (j : Fin 4) (θ : ℝ) (y : Fin 4) : 0 ≤ c4Law j θ y := by
  unfold c4Law
  split_ifs <;> linarith [cos_le_one θ, neg_one_le_cos θ]

theorem c4Law_sum (j : Fin 4) (θ : ℝ) : ∑ y, c4Law j θ y = 1 := by
  fin_cases j <;> simp [c4Law, Fin.sum_univ_succ] <;> ring

theorem c4_fisher_sq (j : Fin 4) (θ : ℝ) :
    fisherSq (c4Law j θ) = 3 * (1 - cos θ)^2 / 4 := by
  fin_cases j <;> simp [fisherSq, c4Law, Fin.sum_univ_succ] <;> ring

theorem c4_fisher (j : Fin 4) (θ : ℝ) :
    fisher (c4Law j θ) = sqrt 3 / 2 * (1 - cos θ) := by
  unfold fisher
  rw [c4_fisher_sq]
  have h : 0 ≤ 1 - cos θ := sub_nonneg.mpr (cos_le_one θ)
  rw [show 3 * (1 - cos θ)^2 / 4 = (sqrt 3 / 2 * (1 - cos θ))^2 by
    have hh := sq_sqrt (by norm_num : (0:ℝ) ≤ 3); nlinarith [sq_nonneg (1 - cos θ)]]
  rw [sqrt_sq]
  positivity

theorem c4_fisher_half (j : Fin 4) (θ : ℝ) :
    fisher (c4Law j θ) = sqrt 3 * sin (θ/2)^2 := by
  rw [c4_fisher, show cos θ = 1 - 2 * sin (θ/2)^2 by
    have hh := Real.cos_two_mul' (θ/2)
    have hs := sin_sq_add_cos_sq (θ/2)
    rw [show 2 * (θ/2) = θ by ring] at hh
    linarith]
  ring

def smallInterval (j : Fin 4) (s : ℝ) : Set ℝ :=
  {θ ∈ Icc (-π) π | fisher (c4Law j θ) ≤ s}

def c4Ball (j : Fin 4) (s : ℝ) : ℝ :=
  (volume (smallInterval j s)).toReal / (2 * π)

def c4Width (s : ℝ) : ℝ := 2 * arcsin (sqrt (s / sqrt 3))

theorem c4_width_nonneg (s : ℝ) : 0 ≤ c4Width s := by
  apply mul_nonneg (by norm_num)
  exact arcsin_nonneg.mpr (sqrt_nonneg _)

theorem c4_width_le_pi (s : ℝ) : c4Width s ≤ π := by
  unfold c4Width
  linarith [arcsin_le_pi_div_two (sqrt (s / sqrt 3))]

/-- Exact sublevel set on one period, for every nonnegative radius up to
the maximal Fisher radius. -/
theorem c4_sublevel_interval (j : Fin 4) {s : ℝ} (hs : 0 ≤ s) (hS : s ≤ sqrt 3) :
    smallInterval j s = Icc (-c4Width s) (c4Width s) := by
  ext θ
  simp only [smallInterval, Set.mem_setOf_eq, Set.mem_Icc, c4_fisher_half]
  have hs3 : 0 < sqrt (3:ℝ) := sqrt_pos.mpr (by norm_num)
  have hq : 0 ≤ s / sqrt 3 := div_nonneg hs hs3.le
  have hq1 : s / sqrt 3 ≤ 1 := (div_le_one hs3).2 hS
  have hqnonneg : 0 ≤ sqrt (s / sqrt 3) := sqrt_nonneg _
  have hqle : sqrt (s / sqrt 3) ≤ 1 := by
    simpa using sqrt_le_sqrt hq1
  have hwidth : c4Width s ≤ π := c4_width_le_pi s
  have hwidth0 : 0 ≤ c4Width s := c4_width_nonneg s
  have key (hθ : -π ≤ θ ∧ θ ≤ π) :
      sqrt 3 * sin (θ/2)^2 ≤ s ↔ |θ| ≤ c4Width s := by
    have habs : 0 ≤ |θ| / 2 := by positivity
    have habsπ : |θ|/2 ≤ π/2 := by
      have hh : |θ| ≤ π := abs_le.mpr ⟨by linarith [hθ.1],hθ.2⟩
      linarith
    have hsin : 0 ≤ sin (|θ|/2) :=
      sin_nonneg_of_nonneg_of_le_pi habs (by linarith [pi_pos,habsπ])
    have hsq : sin (θ/2)^2 = sin (|θ|/2)^2 := by
      rcases le_or_gt 0 θ with hh|hh
      · rw [abs_of_nonneg hh]
      · rw [abs_of_neg hh, neg_div, sin_neg]; ring
    rw [hsq, ← le_div_iff₀' hs3]
    have hsq1 : sin (|θ|/2)^2 ≤ s / sqrt 3 ↔
        sin (|θ|/2) ≤ sqrt (s / sqrt 3) := by
      have h0 := sq_sqrt hq
      constructor <;> intro hh <;> nlinarith [sq_nonneg (sin (|θ|/2) - sqrt (s / sqrt 3))]
    rw [hsq1]
    constructor
    · intro hh
      have hh' := arcsin_le_arcsin hh
      rw [arcsin_sin (by linarith [pi_pos,habs]) habsπ] at hh'
      unfold c4Width
      linarith
    · intro hh
      unfold c4Width at hh
      have hhalf : |θ| / 2 ≤ arcsin (sqrt (s / sqrt 3)) := by linarith
      have hh' := strictMonoOn_sin.monotoneOn
        (show |θ|/2 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos,habs],habsπ⟩)
        (arcsin_mem_Icc _)
        hhalf
      rw [sin_arcsin (by linarith) hqle] at hh'
      exact hh'
  constructor
  · rintro ⟨hθ, hf⟩
    exact abs_le.mp ((key hθ).1 hf)
  · intro hθ
    have hθ' : -π ≤ θ ∧ θ ≤ π := ⟨by linarith [hθ.1,hwidth],by linarith [hθ.2,hwidth]⟩
    exact ⟨hθ', (key hθ').2 (abs_le.mpr hθ)⟩

theorem c4_ball_exact (j : Fin 4) {s : ℝ} (hs : 0 ≤ s) (hS : s ≤ sqrt 3) :
    c4Ball j s = c4Width s / π := by
  rw [c4Ball,c4_sublevel_interval j hs hS,Real.volume_Icc, ENNReal.toReal_ofReal]
  · ring
  · linarith [c4_width_nonneg s]

/-- The derivative at zero of the inverse sine, obtained directly from
the standard sine quotient limit, on the positive side. -/
theorem asin_div_limit :
    Tendsto (fun x : ℝ => arcsin x / x) (𝓝[>] 0) (𝓝 1) := by
  have h₁ : Tendsto arcsin (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_arcsin.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto arcsin (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h₁, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (arcsin_pos.mpr hx0))
  have h₃ := tendsto_sin_div_nhdsNE_zero.comp h₂
  have ht : Tendsto (fun x : ℝ => x / arcsin x) (𝓝[>] 0) (𝓝 1) := by
    refine h₃.congr' ?_
    have hb : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x < 1 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hb] with x hx hb
    have hx0 : 0 < x := hx
    change sin (arcsin x) / arcsin x = x / arcsin x
    rw [sin_arcsin (by linarith) hb.le]
  simpa [inv_div] using ht.inv₀ (by norm_num : (1:ℝ) ≠ 0)

/-- Normalized Haar small-ball mass has the precise half-power law.
The denominator is sqrt radius; the limit constant is 2/(π·3^(1/4)). -/
theorem c4_ball_limit (j : Fin 4) :
    Tendsto (fun s : ℝ => c4Ball j s / sqrt s) (𝓝[>] 0)
      (𝓝 (2 / (π * sqrt (sqrt 3)))) := by
  let x : ℝ → ℝ := fun s => sqrt (s / sqrt 3)
  have h₀ : 0 < sqrt (3:ℝ) := sqrt_pos.2 (by norm_num)
  have hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Continuous x := continuous_sqrt.comp (continuous_id.div_const _)
      simpa [x] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := hs
      exact sqrt_pos.2 (div_pos hs' h₀)
  have hh := (asin_div_limit.comp hx).const_mul (2 / (π * sqrt (sqrt 3)))
  simp only [mul_one] at hh
  refine hh.congr' ?_
  have hsmax : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < sqrt 3 :=
    (eventually_lt_nhds h₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmax] with s hs hsmax
  have hs' : 0 < s := hs
  change 2 / (π * sqrt (sqrt 3)) * (arcsin (x s) / x s) = c4Ball j s / sqrt s
  rw [c4_ball_exact j hs'.le hsmax.le,c4Width]
  dsimp only [x]
  rw [sqrt_div hs'.le]
  have h₀' : sqrt (sqrt (3:ℝ)) ≠ 0 := ne_of_gt (sqrt_pos.2 h₀)
  have hs₀ : sqrt s ≠ 0 := ne_of_gt (sqrt_pos.2 hs')
  field_simp [h₀',hs₀,Real.pi_ne_zero]

#print axioms c4_fisher
#print axioms c4_sublevel_interval
#print axioms c4_ball_exact
#print axioms asin_div_limit
#print axioms c4_ball_limit
end FractalFisher
