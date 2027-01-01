import FractalTimeLawSmooth
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators Topology
namespace FractalTimeGrouping
open FractalCesaro FractalWindowKernel

theorem smooth_kernel_slow (g:ℝ→ℝ) (hc:HasCompactSupport g) (hg:Continuous g) :
    ∃ C:ℝ, 0≤C ∧ ∀ u:ℝ, ‖weightedKernel g u-weightedKernel g 0‖≤C*|u| := by
  let f:ℝ→ℂ:=fun t=>(g t:ℂ)
  have hfc : Continuous f := Complex.continuous_ofReal.comp hg
  have hfs:HasCompactSupport f:=by
    change HasCompactSupport (Complex.ofReal ∘ g)
    exact hc.comp_left (by simp)
  have hi (u:ℝ) : Integrable (fun t=>f t*phase u t):=
    (hfc.mul (continuous_phase u)).integrable_of_hasCompactSupport
      (hfs.mul_right (f':=phase u))
  let m:ℝ→ℝ:=fun t=>|g t| * |t|
  have hm: Integrable m:=by
    have hgc:HasCompactSupport (fun t=>|g t|):=by
      change HasCompactSupport (abs ∘ g)
      exact hc.comp_left (by simp)
    exact (hg.abs.mul continuous_abs).integrable_of_hasCompactSupport (hgc.mul_right (f':=abs))
  refine ⟨∫ t,m t,integral_nonneg (fun t=>mul_nonneg (abs_nonneg _) (abs_nonneg _)),?_⟩
  intro u
  unfold weightedKernel
  rw [←integral_sub (hi u) (hi 0)]
  calc
    _ ≤ ∫ t,‖f t*phase u t-f t*phase 0 t‖:= norm_integral_le_integral_norm _
    _ ≤ ∫ t,|u| *m t:=by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun t=>norm_nonneg _
      · exact hm.const_mul _
      · filter_upwards with t
        rw [←mul_sub,norm_mul,show phase 0 t=1 by simp [phase]]
        have h := mul_le_mul_of_nonneg_left (phase_sub_one_le u t) (norm_nonneg (f t))
        simpa [f,m,Complex.norm_real,Real.norm_eq_abs,abs_mul,mul_comm,mul_left_comm,mul_assoc] using h
    _ = _:=by rw [integral_const_mul,mul_comm]

#print axioms smooth_kernel_slow
end FractalTimeGrouping
