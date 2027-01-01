import FractalTimeLawStability
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.Deriv.Support
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators Topology FourierTransform ENNReal ContDiff
namespace FractalTimeGrouping
open FractalCesaro

theorem smooth_l1_approx (f : ℝ → ℝ) (hf:Integrable f) (ε:ℝ) (hε:0<ε) :
    ∃ g:ℝ→ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ Integrable g ∧
      (∫ t, |f t-g t|)<ε := by
  obtain ⟨g,hc,hd,he⟩ := (memLp_one_iff_integrable.mpr hf).exist_eLpNorm_sub_le
    ENNReal.one_ne_top (le_refl (1:ℝ≥0∞)) (show 0<ε/2 by positivity)
  have hg : Integrable g := hd.continuous.integrable_of_hasCompactSupport hc
  refine ⟨g,hc,hd,hg,?_⟩
  have hh := hf.sub hg
  rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,←ofReal_integral_norm_eq_lintegral_eNorm hh] at he
  have h := (ENNReal.ofReal_le_ofReal_iff (show 0≤ε/2 by positivity)).mp he
  have hnorm : (∫ t, ‖(f-g) t‖) = ∫ t, |f t-g t| := by simp [Real.norm_eq_abs,Pi.sub_apply]
  rw [hnorm] at h
  linarith

def weightedKernel (g : ℝ → ℝ) (u:ℝ) : ℂ := ∫ t, (g t:ℂ)*phase u t

theorem weightedKernel_fourier (g : ℝ → ℝ) (u:ℝ) :
    weightedKernel g u = 𝓕 (fun t:ℝ => (g t:ℂ)) (-u/(2*Real.pi)) := by
  rw [weightedKernel,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  unfold phase
  rw [smul_eq_mul]
  have hphase : Complex.I * (u:ℂ) * (t:ℂ)=(((-2*Real.pi*t*(-u/(2*Real.pi)):ℝ):ℂ))*Complex.I := by
    push_cast
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [hphase]
  ring

theorem smooth_kernel_fast (g : ℝ → ℝ) (hc:HasCompactSupport g) (hd:ContDiff ℝ ∞ g) :
    ∃ C:ℝ,0≤C ∧ ∀ u:ℝ, |u| *‖weightedKernel g u‖≤C := by
  let f : ℝ→ℂ:=fun t=>(g t:ℂ)
  have hd' : ContDiff ℝ 1 f := (Complex.ofRealCLM.contDiff.comp hd).of_le (by simp)
  have hc' : HasCompactSupport f := by
    change HasCompactSupport (Complex.ofReal ∘ g)
    apply hc.comp_left
    simp
  have h0 : Integrable f := hd'.continuous.integrable_of_hasCompactSupport hc'
  have h1 : Integrable (deriv f) := (hd'.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hc'.deriv
  have hInt (k:ℕ) (hk:k≤1):Integrable (iteratedDeriv k f) := by
    have h:k=0∨k=1 := by omega
    rcases h with rfl|rfl
    · simpa using h0
    · simpa using h1
  let C0 := (∫ v, ‖f v‖) + (2*Real.pi)⁻¹ * ∫ v, ‖deriv f v‖
  have hC0:0≤C0 := by dsimp [C0]; positivity
  refine ⟨2*Real.pi*C0,by positivity,?_⟩
  intro u
  have h:=Real.one_add_pow_mul_norm_fourier_le hd' hInt (-u/(2*Real.pi))
  simp only [pow_one,iteratedDeriv_one,abs_div,abs_neg,abs_of_pos (show 0<2*Real.pi by positivity)] at h
  rw [weightedKernel_fourier]
  change |u| *‖𝓕 f (-u/(2*Real.pi))‖≤2*Real.pi*C0
  have h' : |u|/(2*Real.pi)*‖𝓕 f (-u/(2*Real.pi))‖ ≤ C0 := by
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (by simpa [C0,add_mul] using h)
  have hp:0<2*Real.pi:=by positivity
  calc
    _ = (2*Real.pi)*(|u|/(2*Real.pi)*‖𝓕 f (-u/(2*Real.pi))‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h' hp.le

#print axioms smooth_l1_approx
#print axioms weightedKernel_fourier
#print axioms smooth_kernel_fast
end FractalTimeGrouping
