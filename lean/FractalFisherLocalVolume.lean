import FractalFisherC5Constant
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Quantitative local ellipse squeeze for differentiable phase maps
with injective linearization. Work in ℂ ≃ ℝ² to use the exact disk
volume formula. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace FractalFisher

variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def ellipse (T : ℂ ≃L[ℝ] ℂ) (r:ℝ) : Set ℂ :=
  T ⁻¹' Metric.closedBall 0 r

lemma ellipse_volume (T : ℂ ≃L[ℝ] ℂ) {r:ℝ} (hr:0≤r) :
    (volume (ellipse T r)).toReal =
      |LinearMap.det (T.symm : ℂ →ₗ[ℝ] ℂ)| * (π*r^2) := by
  unfold ellipse
  rw [Measure.addHaar_preimage_continuousLinearEquiv,
    Complex.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm]

lemma ellipse_finite (T : ℂ ≃L[ℝ] ℂ) (r:ℝ) :
    volume (ellipse T r) ≠ ⊤ := by
  unfold ellipse
  rw [Measure.addHaar_preimage_continuousLinearEquiv,Complex.volume_closedBall]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)

def localBall (f:ℂ→F) (δ s:ℝ) : Set ℂ :=
  {x | ‖x‖≤δ ∧ ‖f x‖≤s}

/-- Linearization supplies arbitrarily tight multiplicative estimates
on a sufficiently small closed disk. -/
lemma local_norm_comparison (f : ℂ→F) (L : ℂ→L[ℝ] F) (T : ℂ≃L[ℝ]ℂ)
    (h0:f 0=0) (hf : HasFDerivAt f L 0) (heq : ∀ x, ‖L x‖=‖T x‖)
    {ε:ℝ} (hε:0<ε) :
    ∃ δ>0, ∀ x:ℂ, ‖x‖≤δ →
      (1-ε)*‖T x‖≤‖f x‖ ∧ ‖f x‖≤(1+ε)*‖T x‖ := by
  let N : ℝ := ‖(T.symm : ℂ→L[ℝ]ℂ)‖+1
  have hN:0<N := by dsimp [N]; positivity
  have hb := hf.isLittleO.bound (show 0<ε/N by positivity)
  simp only [sub_zero,h0] at hb
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨r/2,by positivity,fun x hx=>?_⟩
  have hlocal : ‖f x-L x‖≤ε/N*‖x‖ := hball (by
    rw [Metric.mem_ball,dist_zero_right]; linarith)
  have hT : ‖x‖≤N*‖T x‖ := by
    have h:= (T.symm : ℂ→L[ℝ]ℂ).le_opNorm (T x)
    simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) (norm_nonneg _))
  have hlocal' : ‖f x-L x‖≤ε*‖T x‖ := by
    calc
      _≤ε/N*(N*‖T x‖) := hlocal.trans (mul_le_mul_of_nonneg_left hT (by positivity))
      _=_ := by field_simp
  have h₁ : ‖f x‖≤ ‖L x‖+‖f x-L x‖ := by
    have h:=norm_add_le (L x) (f x-L x)
    rw [show L x+(f x-L x)=f x by abel] at h
    exact h
  have h₂ : ‖L x‖≤‖f x‖+‖f x-L x‖ := by
    have h:=norm_sub_le (f x) (f x-L x)
    rw [show f x-(f x-L x)=L x by abel] at h
    exact h
  rw [heq] at h₁ h₂
  constructor <;> nlinarith

/-- For each prescribed relative error, the two linear ellipses give
a rigorous eventual inclusion around the phase point, before taking
any measure. -/
theorem local_ellipse_squeeze (f : ℂ→F) (L : ℂ→L[ℝ] F) (T : ℂ≃L[ℝ]ℂ)
    (h0:f 0=0) (hf : HasFDerivAt f L 0) (heq : ∀ x, ‖L x‖=‖T x‖)
    {ε:ℝ} (hε:0<ε) (hε₁:ε<1) :
    ∃ δ>0, ∀ᶠ s : ℝ in 𝓝[>] 0,
      ellipse T (s/(1+ε)) ⊆ localBall f δ s ∧
      localBall f δ s ⊆ ellipse T (s/(1-ε)) := by
  obtain ⟨δ,hδ,hδf⟩ := local_norm_comparison f L T h0 hf heq hε
  refine ⟨δ,hδ,?_⟩
  let N : ℝ := ‖(T.symm : ℂ→L[ℝ]ℂ)‖ + 1
  have hN : 0<N := by dsimp [N]; positivity
  have hclose : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < δ*(1+ε)/N :=
    (eventually_lt_nhds (by positivity : (0:ℝ)<δ*(1+ε)/N)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hclose] with s hs hclose
  have hspos : 0 < s := hs
  constructor
  · intro x hx
    have hTx : ‖T x‖≤s/(1+ε) := by
      simpa [ellipse,Metric.mem_closedBall,dist_zero_right] using hx
    have hT : ‖x‖≤N*‖T x‖ := by
      have h:= (T.symm : ℂ→L[ℝ]ℂ).le_opNorm (T x)
      simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) (norm_nonneg _))
    have hxδ : ‖x‖≤δ := by
      have hh : N*‖T x‖ ≤ N*(s/(1+ε)) := mul_le_mul_of_nonneg_left hTx hN.le
      have hbound : N*(s/(1+ε)) ≤ δ := by
        have hb := (lt_div_iff₀ hN).mp hclose
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (by positivity : 0<1+ε)).2 (by linarith)
      exact hT.trans (hh.trans hbound)
    refine ⟨hxδ,?_⟩
    exact (hδf x hxδ).2.trans (by linarith [(le_div_iff₀ (by positivity : 0<1+ε)).mp hTx])
  · intro x hx
    have hh: (1-ε)*‖T x‖≤s := (hδf x hx.1).1.trans hx.2
    have hh': ‖T x‖≤s/(1-ε) := (le_div_iff₀ (by linarith : 0<1-ε)).2 (by linarith)
    simpa [ellipse,Metric.mem_closedBall,dist_zero_right] using hh'

/-- The exact first-order local volume bounds from the determinant;
no volume asymptotic is supplied as an assumption. -/
theorem local_area_bounds (f : ℂ→F) (L : ℂ→L[ℝ] F) (T : ℂ≃L[ℝ]ℂ)
    (h0:f 0=0) (hf : HasFDerivAt f L 0) (heq : ∀ x, ‖L x‖=‖T x‖)
    {ε:ℝ} (hε:0<ε) (hε₁:ε<1) :
    ∃ δ>0, ∀ᶠ s : ℝ in 𝓝[>] 0,
      |LinearMap.det (T.symm : ℂ→ₗ[ℝ]ℂ)| * π / (1+ε)^2 ≤
        (volume (localBall f δ s)).toReal / s^2 ∧
      (volume (localBall f δ s)).toReal / s^2 ≤
        |LinearMap.det (T.symm : ℂ→ₗ[ℝ]ℂ)| * π / (1-ε)^2 := by
  obtain ⟨δ,hδ,h⟩:=local_ellipse_squeeze f L T h0 hf heq hε hε₁
  refine ⟨δ,hδ,?_⟩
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

#print axioms ellipse_volume
#print axioms local_norm_comparison
#print axioms local_ellipse_squeeze
#print axioms local_area_bounds
end FractalFisher
