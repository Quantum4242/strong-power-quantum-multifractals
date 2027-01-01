import FractalFisherC5Jacobian

/-! Evaluation of the sum of the four local Fisher ellipse coefficients.
These algebraic evaluations are separate from the analytic local
volume approximation. -/
noncomputable section
open Real Set Finset Filter
open scoped Topology
namespace FractalFisher

lemma sin_two_fifths_sq : sin (2*π/5)^2 = (5+sqrt 5)/8 := by
  have h:=sin_sq_add_cos_sq (2*π/5)
  rw [cos_two_fifths] at h
  unfold a5 at h
  nlinarith [sq_sqrt (by norm_num:(0:ℝ)≤5)]

lemma sin_four_fifths_sq : sin (4*π/5)^2 = (5-sqrt 5)/8 := by
  have h:=sin_sq_add_cos_sq (4*π/5)
  rw [cos_four_fifths] at h
  unfold b5 at h
  nlinarith [sq_sqrt (by norm_num:(0:ℝ)≤5)]

lemma sin_sq_recip_sum :
    (sin (2*π/5)^2)⁻¹+(sin (4*π/5)^2)⁻¹ = 4 := by
  rw [sin_two_fifths_sq,sin_four_fifths_sq]
  have h5 := sq_sqrt (by norm_num:(0:ℝ)≤5)
  have hlt : sqrt (5:ℝ)<5 := by
    nlinarith [sqrt_nonneg (5:ℝ)]
  have hne₁ : (5+sqrt 5)/8≠0 := by positivity
  have hne₂ : (5-sqrt 5)/8≠0 := by positivity
  field_simp [hne₁,hne₂]
  nlinarith

lemma c5_flat_det_formula {t u : ℝ} (ht:t ∈ Icc (-π) π) (hu:u ∈ Icc (-π) π)
    (h:c5Flat t u) :
    sqrt (c5FisherDet t u)=8*sqrt 5/25*sin t^2 := by
  obtain ⟨he,hc⟩:=(c5Flat_classification ht hu).mp h
  rw [he]
  apply c5_fisher_sqrt_det
  rw [←cos_eq_abs_cos t]
  rcases hc with hc|hc
  · rw [hc,cos_two_fifths]; exact Or.inl rfl
  · rw [hc,cos_four_fifths]; exact Or.inr rfl

theorem c5_flat_regular {t u : ℝ} (ht:t ∈ Icc (-π) π) (hu:u ∈ Icc (-π) π)
    (h:c5Flat t u) :
    0 < c5FisherDet t u := by
  have hh := c5_flat_det_formula ht hu h
  obtain ⟨he,hc⟩:=(c5Flat_classification ht hu).mp h
  have hsin : sin t^2 > 0 := by
    have hez : sin t^2 = sin |t|^2 := by
      rcases le_or_gt 0 t with hn|hn
      · rw [abs_of_nonneg hn]
      · rw [abs_of_neg hn,sin_neg]; ring
    rw [hez]
    rcases hc with hc|hc
    · rw [hc,sin_two_fifths_sq]; positivity
    · rw [hc,sin_four_fifths_sq]
      have hs:sqrt (5:ℝ)<5 := by nlinarith [sqrt_nonneg (5:ℝ),sq_sqrt (by norm_num:(0:ℝ)≤5)]
      positivity
  have hp : 0 < sqrt (c5FisherDet t u) := by rw [hh]; positivity
  exact sqrt_pos.mp hp

/-- The normalized first-order local ellipse coefficient attached to
one of the flat points is one over (4π·sqrt Fisher determinant). -/
def localCoeff5 (t:ℝ) : ℝ := 1/(4*π*sqrt (c5FisherDet t (-t)))

lemma localCoeff_formula (t : ℝ) (ht:cos t = a5 ∨ cos t = b5) :
    localCoeff5 t = 25/(32*π*sqrt 5*sin t^2) := by
  unfold localCoeff5
  rw [c5_fisher_sqrt_det t ht]
  ring

lemma localCoeff_neg (t : ℝ) (ht:cos t = a5 ∨ cos t = b5) :
    localCoeff5 (-t) = localCoeff5 t := by
  rw [localCoeff_formula _ (by rwa [cos_neg]),localCoeff_formula _ ht,sin_neg]
  ring

theorem c5_four_coeff_sum :
    localCoeff5 (2*π/5) + localCoeff5 (-(2*π/5)) +
      localCoeff5 (4*π/5) + localCoeff5 (-(4*π/5)) = 5*sqrt 5/(4*π) := by
  have ha : cos (2*π/5)=a5∨cos (2*π/5)=b5 := Or.inl cos_two_fifths
  have hb : cos (4*π/5)=a5∨cos (4*π/5)=b5 := Or.inr cos_four_fifths
  rw [localCoeff_neg _ ha,localCoeff_neg _ hb, localCoeff_formula _ ha,localCoeff_formula _ hb]
  have hsum := sin_sq_recip_sum
  have h5 := sq_sqrt (by norm_num:(0:ℝ)≤5)
  calc
    _ = 2*(25/(32*π*sqrt 5))*((sin (2*π/5)^2)⁻¹+(sin (4*π/5)^2)⁻¹) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by
      rw [hsum]
      have hne : sqrt (5:ℝ)≠0 := by positivity
      field_simp [hne,pi_ne_zero]
      nlinarith

#print axioms c5_flat_regular
#print axioms c5_four_coeff_sum
end FractalFisher
