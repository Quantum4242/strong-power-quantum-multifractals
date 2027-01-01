import CyclePilotMatrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-! Physical finite-window averaging and the exact equal-energy Cesàro filter.
All limits here are for the actual time integral, not a stipulated selector. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate
namespace FractalCesaro

def phase (g t : ℝ) : ℂ := Complex.exp (Complex.I * (g:ℂ) * (t:ℂ))
def avg (f : ℝ → ℂ) (T:ℝ) : ℂ := (T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, f t

theorem continuous_phase (g:ℝ) : Continuous (phase g) := by
  unfold phase
  fun_prop

theorem phase_norm (g t:ℝ) : ‖phase g t‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem phase_sub (g h t:ℝ) : phase g t * conj (phase h t) = phase (g-h) t := by
  rw [phase,phase,phase,←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp [map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring

theorem integral_phase (g T:ℝ) (hg:g ≠ 0) :
    (∫ t in (0:ℝ)..T, phase g t) =
      (phase g T - 1) / (Complex.I * (g:ℂ)) := by
  let c : ℂ := Complex.I * (g:ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hg)
  have D : ∀ x : ℝ, HasDerivAt (fun y:ℝ => Complex.exp (c * y) / c)
      (Complex.exp (c*x)) x := by
    intro x
    conv => congr
    rw [←mul_div_cancel_right₀ (Complex.exp (c*x)) hc]
    apply ((Complex.hasDerivAt_exp _).comp x _).div_const c
    simpa only [mul_one] using! ((hasDerivAt_id (x:ℂ)).const_mul _).comp_ofReal
  change (∫ t in (0:ℝ)..T,Complex.exp (c*t)) = _
  rw [intervalIntegral.integral_deriv_eq_sub' _ (funext fun x => (D x).deriv)
    (fun x _ => (D x).differentiableAt)]
  · simp only [phase,c,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    ring
  · fun_prop

theorem filter_limit (g:ℝ) :
    Tendsto (fun T:ℝ => avg (phase g) T) atTop (𝓝 (if g=0 then 1 else 0)) := by
  by_cases hg:g=0
  · subst g
    simp only [if_pos rfl]
    apply (tendsto_const_nhds : Tendsto (fun _:ℝ => (1:ℂ)) atTop (𝓝 1)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    simp [avg,phase,intervalIntegral.integral_const,Complex.real_smul,Complex.ofReal_ne_zero.mpr (ne_of_gt hT)]
  · rw [if_neg hg, tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun T:ℝ => (2/‖Complex.I*(g:ℂ)‖)*T⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2/‖Complex.I*(g:ℂ)‖)
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [avg,integral_phase g T hg,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hT.le,norm_div]
    have hb : ‖phase g T-1‖ ≤ 2 := by
      calc
        _ ≤ ‖phase g T‖+ ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = _ := by simp [phase_norm]; norm_num
    rw [mul_comm (2/‖Complex.I*(g:ℂ)‖)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (norm_nonneg _)) (inv_nonneg.mpr hT.le)

variable {S : Type*} [Fintype S]
def amplitude (E:S→ℝ) (a:S→ℂ) (t:ℝ) : ℂ := ∑ i, a i * phase (E i) t
def coeff (a:S→ℂ) (i j:S) : ℂ := a i * conj (a j)

theorem amplitude_sq (E:S→ℝ) (a:S→ℂ) (t:ℝ) :
    (Complex.normSq (amplitude E a t):ℂ) =
      ∑ i, ∑ j, coeff a i j * phase (E i-E j) t := by
  rw [← Complex.mul_conj]
  unfold amplitude coeff
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [map_mul]
  rw [show a i * phase (E i) t * (conj (a j) * conj (phase (E j) t)) =
      (a i * conj (a j)) * (phase (E i) t * conj (phase (E j) t)) by ring]
  rw [phase_sub]

theorem average_expansion (E:S→ℝ) (a:S→ℂ) (T:ℝ) :
    avg (fun t => (Complex.normSq (amplitude E a t):ℂ)) T =
      ∑ i, ∑ j, coeff a i j * avg (phase (E i-E j)) T := by
  classical
  unfold avg
  simp_rw [amplitude_sq]
  have hc (i j:S) : Continuous (fun t => coeff a i j * phase (E i - E j) t) :=
    continuous_const.mul (continuous_phase _)
  rw [intervalIntegral.integral_finsetSum]
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · simp only [Finset.mul_sum, intervalIntegral.integral_const_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    · intro j hj
      exact (hc i j).intervalIntegrable _ _
  · intro i hi
    exact (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable _ _

/-- Actual scalar Cesàro limit for any finite real spectrum including zero
and arbitrary complex amplitudes. The product endpoint below instantiates
this with genuine strong-product energy levels. -/
theorem cesaro_limit (E:S→ℝ) (a:S→ℂ) :
    Tendsto (fun T:ℝ => avg (fun t => (Complex.normSq (amplitude E a t):ℂ)) T) atTop
      (𝓝 (∑ i, ∑ j, if E i=E j then coeff a i j else 0)) := by
  classical
  have h (i j:S) : Tendsto (fun T:ℝ => coeff a i j * avg (phase (E i-E j)) T) atTop
      (𝓝 (if E i=E j then coeff a i j else 0)) := by
    have ht := (filter_limit (E i-E j)).const_mul (coeff a i j)
    simpa [sub_eq_zero, mul_ite] using ht
  simpa only [average_expansion] using
    (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => h i j)))

#print axioms phase_norm
#print axioms phase_sub
#print axioms integral_phase
#print axioms filter_limit
#print axioms amplitude_sq
#print axioms average_expansion
#print axioms cesaro_limit
end FractalCesaro
