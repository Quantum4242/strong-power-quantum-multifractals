import FractalFisherC5Local

/-! The local ellipse estimate remains valid on an arbitrarily small
chosen disk, so several separated flat points can have disjoint charts. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace FractalFisher
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem local_ellipse_squeeze_small (f : ℂ→F) (L : ℂ→L[ℝ] F) (T : ℂ≃L[ℝ]ℂ)
    (h0:f 0=0) (hf : HasFDerivAt f L 0) (heq : ∀ x, ‖L x‖=‖T x‖)
    {ε : ℝ} (hε : 0<ε) (hε₁ : ε<1) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ δ>0, δ≤ρ ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
      ellipse T (s/(1+ε)) ⊆ localBall f δ s ∧
      localBall f δ s ⊆ ellipse T (s/(1-ε)) := by
  obtain ⟨δ,hδ,h⟩:=local_ellipse_squeeze f L T h0 hf heq hε hε₁
  refine ⟨min δ ρ,lt_min hδ hρ,min_le_right _ _,?_⟩
  let N : ℝ := ‖(T.symm : ℂ→L[ℝ]ℂ)‖ + 1
  have hN : 0<N := by dsimp [N]; positivity
  have hclose : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < ρ*(1+ε)/N :=
    (eventually_lt_nhds (by positivity : (0:ℝ)<ρ*(1+ε)/N)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h,hclose] with s ⟨h1,h2⟩ hc
  constructor
  · intro x hx
    have hx₀:=h1 hx
    have hTx : ‖T x‖≤s/(1+ε) := by
      simpa [ellipse,Metric.mem_closedBall,dist_zero_right] using hx
    have hT : ‖x‖≤N*‖T x‖ := by
      have h:= (T.symm : ℂ→L[ℝ]ℂ).le_opNorm (T x)
      simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) (norm_nonneg _))
    have hxr : ‖x‖≤ρ := by
      have hh : N*‖T x‖ ≤ N*(s/(1+ε)) := mul_le_mul_of_nonneg_left hTx hN.le
      have hb := (lt_div_iff₀ hN).mp hc
      have hbound : N*(s/(1+ε))≤ρ := by
        rw [←mul_div_assoc]
        exact (div_le_iff₀ (by positivity : 0<1+ε)).2 (by linarith)
      exact hT.trans (hh.trans hbound)
    exact ⟨le_min hx₀.1 hxr,hx₀.2⟩
  · intro x hx
    exact h2 ⟨hx.1.trans (min_le_left _ _),hx.2⟩

theorem local_area_bounds_small (f : ℂ→F) (L : ℂ→L[ℝ] F) (T : ℂ≃L[ℝ]ℂ)
    (h0:f 0=0) (hf : HasFDerivAt f L 0) (heq : ∀ x, ‖L x‖=‖T x‖)
    {ε:ℝ} (hε:0<ε) (hε₁:ε<1) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ δ>0, δ≤ρ ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
      |LinearMap.det (T.symm : ℂ→ₗ[ℝ]ℂ)| * π / (1+ε)^2 ≤
        (volume (localBall f δ s)).toReal / s^2 ∧
      (volume (localBall f δ s)).toReal / s^2 ≤
        |LinearMap.det (T.symm : ℂ→ₗ[ℝ]ℂ)| * π / (1-ε)^2 := by
  obtain ⟨δ,hδ,hδρ,h⟩:=local_ellipse_squeeze_small f L T h0 hf heq hε hε₁ hρ
  refine ⟨δ,hδ,hδρ,?_⟩
  filter_upwards [self_mem_nhdsWithin,h] with s hs ⟨hsub₁,hsub₂⟩
  have hspos : 0<s := hs
  have hfinite : volume (localBall f δ s) ≠ ⊤ :=
    ne_top_of_le_ne_top (ellipse_finite T (s/(1-ε))) (measure_mono hsub₂)
  have hl := ENNReal.toReal_mono hfinite (measure_mono hsub₁)
  have hu := ENNReal.toReal_mono (ellipse_finite T _) (measure_mono hsub₂)
  rw [ellipse_volume T (by positivity)] at hl
  rw [ellipse_volume T (div_nonneg hspos.le (by linarith))] at hu
  constructor
  · convert div_le_div_of_nonneg_right hl (sq_nonneg s) using 1
    field_simp [ne_of_gt hspos,show 1+ε≠0 by positivity]
  · convert div_le_div_of_nonneg_right hu (sq_nonneg s) using 1
    field_simp [ne_of_gt hspos,show 1-ε≠0 by linarith]

theorem c5_local_area_small {t u:ℝ} (ht:t∈Icc (-π) π) (hu:u∈Icc (-π) π)
    (h:c5Flat t u) {ε:ℝ} (hε:0<ε) (hε₁:ε<1) {ρ:ℝ} (hρ:0<ρ) :
    ∃ δ>0, δ≤ρ ∧ ∀ᶠ s:ℝ in 𝓝[>] 0,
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
  obtain ⟨δ,hδ,hδρ,hb⟩ := local_area_bounds_small (c5Offset t (-t)) (c5L t (-t))
    (c5Ellipse (c5g t) hg) (c5Offset_zero _ _ h) (c5Offset_deriv _ _)
    (c5L_norm t hcos hg) hε hε₁ hρ
  refine ⟨δ,hδ,hδρ,?_⟩
  filter_upwards [hb] with s hs
  rw [c5Ellipse_det_abs t hcos hg] at hs
  convert hs using 2 <;> simp [div_eq_mul_inv,mul_inv_rev] <;> ring

/-- Compactness excludes all probability mass in the complement of any
open neighborhood of every zero, for all sufficiently small radii. -/
lemma compact_sublevel_localizes (K : Set ℂ) (hK : IsCompact K)
    (f : ℂ→ℝ) (hf : Continuous f) (hn : ∀ x, 0≤f x)
    (U : Set ℂ) (hU : IsOpen U) (hz : ∀ x∈K, f x=0 → x∈U) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, {x∈K | f x≤s} ⊆ U := by
  by_cases he : (K∩Uᶜ).Nonempty
  · have hkc := hK.inter_right hU.isClosed_compl
    obtain ⟨x,hx,hmin⟩ := hkc.exists_isMinOn he hf.continuousOn
    have hpos : 0 < f x := by
      refine lt_of_le_of_ne (hn x) (fun hh=>?_ )
      exact hx.2 (hz x hx.1 hh.symm)
    have hc : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < f x :=
      (eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds
    filter_upwards [hc] with s hs y hy
    by_contra hnot
    have hh := hmin (show y∈K∩Uᶜ from ⟨hy.1,hnot⟩)
    exact (not_le_of_gt hs) (hh.trans hy.2)
  · exact Eventually.of_forall (by
      intro s y hy
      by_contra hnot
      exact he ⟨y,hy.1,hnot⟩)

#print axioms local_area_bounds_small
#print axioms c5_local_area_small
#print axioms compact_sublevel_localizes
end FractalFisher
