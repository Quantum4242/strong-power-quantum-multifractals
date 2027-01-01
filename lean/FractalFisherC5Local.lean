import FractalFisherLocalVolume

/-! Instantiate the analytic local ellipse bounds for the C5 phase map.
The angular tangent coordinates are represented by a complex increment. -/
noncomputable section
open Real Set Finset Filter MeasureTheory
open scoped Topology ENNReal
namespace FractalFisher

def c5Offset (t u:ℝ) (z:ℂ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun j => sqrt 5 * (c5Prob (t+z.re) (u+z.im) j-1/5))

def c5RowL (t u:ℝ) (j:Fin 5) : ℂ→L[ℝ]ℝ :=
  (sqrt 5*c5GradT t u j) • Complex.reCLM +
    (sqrt 5*c5GradU t u j) • Complex.imCLM

def c5L (t u:ℝ) : ℂ→L[ℝ]EuclideanSpace ℝ (Fin 5) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (c5RowL t u))

lemma c5RowL_apply (t u:ℝ) (j:Fin 5) (z:ℂ) :
    c5RowL t u j z = sqrt 5*c5GradT t u j*z.re +
      sqrt 5*c5GradU t u j*z.im := by rfl

lemma c5L_apply (t u:ℝ) (z:ℂ) (j:Fin 5) :
    (c5L t u z).ofLp j = c5RowL t u j z := rfl

lemma c5Offset_zero (t u:ℝ) (h:c5Flat t u) : c5Offset t u 0=0 := by
  apply WithLp.ofLp_injective
  funext j
  simp [c5Offset,h j]

lemma c5Offset_deriv (t u:ℝ) : HasFDerivAt (c5Offset t u) (c5L t u) 0 := by
  unfold c5Offset c5L
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
  apply hasFDerivAt_pi.mpr
  intro j
  have ht : HasFDerivAt (fun z:ℂ=>t+z.re) Complex.reCLM 0 :=
    (Complex.reCLM.hasFDerivAt (x:=0)).const_add t
  have hu : HasFDerivAt (fun z:ℂ=>u+z.im) Complex.imCLM 0 :=
    (Complex.imCLM.hasFDerivAt (x:=0)).const_add u
  have hh := ((ht.cos.const_mul (4*c5A j)).add (hu.cos.const_mul (4*c5B j))).add
      ((ht.sub hu).cos.const_mul (8*c5A j*c5B j))
  have hh' := ((hh.const_add (1+4*(c5A j)^2+4*(c5B j)^2)).const_mul (sqrt 5/25)).sub_const (sqrt 5/5)
  convert hh' using 1
  · funext z
    unfold c5Prob
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  · ext z
    simp [c5RowL,c5GradT,c5GradU]
    ring

def ellipseLinear (g:ℝ) : ℂ→L[ℝ]ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (((g*sqrt 5) • (Complex.reCLM+Complex.imCLM)).prod
      ((5*g) • (Complex.reCLM-Complex.imCLM)))

lemma ellipseLinear_re (g:ℝ) (z:ℂ) :
    (ellipseLinear g z).re=g*sqrt 5*(z.re+z.im) := by
  simp [ellipseLinear,Complex.equivRealProdCLM_symm_apply]
  ring

lemma ellipseLinear_im (g:ℝ) (z:ℂ) :
    (ellipseLinear g z).im=5*g*(z.re-z.im) := by
  simp [ellipseLinear,Complex.equivRealProdCLM_symm_apply]

lemma ellipseLinear_det (g:ℝ) :
    LinearMap.det (ellipseLinear g : ℂ→ₗ[ℝ]ℂ) = -10*sqrt 5*g^2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
  simp [Complex.coe_basisOneI_repr,Complex.coe_basisOneI,ellipseLinear_re,ellipseLinear_im]
  ring

def c5Ellipse (g:ℝ) (hg:g≠0) : ℂ≃L[ℝ]ℂ :=
  ((ellipseLinear g : ℂ→ₗ[ℝ]ℂ).equivOfDetNeZero
    (by rw [ellipseLinear_det]; positivity)).toContinuousLinearEquiv

lemma c5Ellipse_apply (g:ℝ) (hg:g≠0) (z:ℂ) : c5Ellipse g hg z=ellipseLinear g z := rfl

lemma c5L_norm (t:ℝ) (ht:cos t=a5∨cos t=b5) (hg:c5g t≠0) (z:ℂ) :
    ‖c5L t (-t) z‖=‖c5Ellipse (c5g t) hg z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,Complex.sq_norm,c5Ellipse_apply,Complex.normSq_apply,
    ellipseLinear_re,ellipseLinear_im]
  simp_rw [c5L_apply,c5RowL_apply,Real.norm_eq_abs,sq_abs]
  rcases ht with ha|hb
  · obtain ⟨h1,h2⟩:=a5_rows t ha
    rw [h1,h2]
    simp [Fin.sum_univ_succ]
    nlinarith only [congrArg (fun x=>x*(c5g t)^2*z.re^2) (sq_sqrt (by norm_num:(0:ℝ)≤5)),
      congrArg (fun x=>x*(c5g t)^2*z.im^2) (sq_sqrt (by norm_num:(0:ℝ)≤5)),
      congrArg (fun x=>x*(c5g t)^2*z.re*z.im) (sq_sqrt (by norm_num:(0:ℝ)≤5))]
  · obtain ⟨h1,h2⟩:=b5_rows t hb
    rw [h1,h2]
    simp [Fin.sum_univ_succ]
    nlinarith only [congrArg (fun x=>x*(c5g t)^2*z.re^2) (sq_sqrt (by norm_num:(0:ℝ)≤5)),
      congrArg (fun x=>x*(c5g t)^2*z.im^2) (sq_sqrt (by norm_num:(0:ℝ)≤5)),
      congrArg (fun x=>x*(c5g t)^2*z.re*z.im) (sq_sqrt (by norm_num:(0:ℝ)≤5))]

lemma c5Ellipse_det_abs (t:ℝ) (ht:cos t=a5∨cos t=b5) (hg:c5g t≠0) :
    |LinearMap.det ((c5Ellipse (c5g t) hg).symm : ℂ→ₗ[ℝ]ℂ)| =
      (sqrt (c5FisherDet t (-t)))⁻¹ := by
  change |LinearMap.det ((c5Ellipse (c5g t) hg).toLinearEquiv.symm : ℂ→ₗ[ℝ]ℂ)| = _
  rw [LinearEquiv.det_coe_symm]
  change |(LinearMap.det (ellipseLinear (c5g t) : ℂ→ₗ[ℝ]ℂ))⁻¹| = _
  rw [ellipseLinear_det,abs_inv, c5_fisher_det t ht]
  have he : |(-10:ℝ)*sqrt 5*(c5g t)^2| = 10*sqrt 5*(c5g t)^2 := by
    have hnonneg : (0:ℝ)≤10*sqrt 5*(c5g t)^2 := by positivity
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [he]
  congr 1
  have he' : 500*(c5g t)^4=(10*sqrt 5*(c5g t)^2)^2 := by
    nlinarith only [congrArg (fun x=>x*(c5g t)^4) (sq_sqrt (by norm_num:(0:ℝ)≤5))]
  rw [he',sqrt_sq]
  positivity

/-- Each explicitly classified flat phase has the sharp local area
coefficient with arbitrary prescribed multiplicative error. -/
theorem c5_local_area {t u:ℝ} (ht:t∈Icc (-π) π) (hu:u∈Icc (-π) π)
    (h:c5Flat t u) {ε:ℝ} (hε:0<ε) (hε₁:ε<1) :
    ∃ δ>0, ∀ᶠ s:ℝ in 𝓝[>] 0,
      π/(sqrt (c5FisherDet t u)*(1+ε)^2) ≤
        (volume (localBall (c5Offset t u) δ s)).toReal/s^2 ∧
      (volume (localBall (c5Offset t u) δ s)).toReal/s^2 ≤
        π/(sqrt (c5FisherDet t u)*(1-ε)^2) := by
  obtain ⟨he,hc⟩:=(c5Flat_classification ht hu).mp h
  have hcos:cos t=a5∨cos t=b5 := by
    rw [←cos_eq_abs_cos t]
    rcases hc with ha|hb
    · rw [ha,cos_two_fifths]; exact Or.inl rfl
    · rw [hb,cos_four_fifths]; exact Or.inr rfl
  have hg : c5g t≠0 := by
    intro hz
    have hp := c5_flat_regular ht hu h
    rw [he,c5_fisher_det t hcos,hz] at hp
    norm_num at hp
  subst u
  obtain ⟨δ,hδ,hb⟩ := local_area_bounds (c5Offset t (-t)) (c5L t (-t))
    (c5Ellipse (c5g t) hg) (c5Offset_zero _ _ h) (c5Offset_deriv _ _)
    (c5L_norm t hcos hg) hε hε₁
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hb] with s hs
  rw [c5Ellipse_det_abs t hcos hg] at hs
  convert hs using 2 <;> simp [div_eq_mul_inv,mul_inv_rev] <;> ring

#print axioms c5_local_area
#print axioms c5Offset_deriv
#print axioms ellipseLinear_det
#print axioms c5L_norm
end FractalFisher
