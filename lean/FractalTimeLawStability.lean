import FractalTimePhysical
import FractalFiniteInfoTiming
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate Matrix
namespace FractalTimeGrouping
variable {X : Type*} [Fintype X]

/-- Dimension-independent stability of an entire observation law under a
change of the rescaled time density. -/
theorem weighted_readout_l1 (p : ℝ → X → ℝ) (f g : ℝ → ℝ)
    (hp : ∀ t x, 0 ≤ p t x) (hs : ∀ t, ∑ x,p t x = 1)
    (hf : ∀ x, Integrable (fun t => f t * p t x))
    (hg : ∀ x, Integrable (fun t => g t * p t x)) :
    (∑ x, |(∫ t, f t * p t x) - (∫ t, g t * p t x)|)
      ≤ ∫ t, |f t - g t| := by
  have hi (x:X) : Integrable (fun t => (f t - g t) * p t x) := by
    convert (hf x).sub (hg x) using 1
    funext t
    simp only [Pi.sub_apply,sub_mul]
  have hj (x:X) : Integrable (fun t => |f t-g t| *p t x) := by
    have h : (fun t => |(f t-g t)*p t x|) = fun t => |f t-g t| *p t x := by
      funext t
      rw [abs_mul,abs_of_nonneg (hp t x)]
    rw [←h]
    exact (hi x).abs
  calc
    _ = ∑ x, |∫ t, (f t - g t) * p t x| := by
      apply sum_congr rfl
      intro x _
      simp only [sub_mul,integral_sub (hf x) (hg x)]
    _ ≤ ∑ x, ∫ t, |f t-g t| *p t x := by
      apply sum_le_sum
      intro x _
      simpa only [abs_mul,abs_of_nonneg (hp _ x),Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f:=fun t => (f t-g t)*p t x))
    _ = ∫ t, ∑ x, |f t-g t| *p t x := by
      rw [integral_finsetSum]
      exact fun i _ => hj i
    _ = ∫ t, |f t-g t| := by
      congr 1
      funext t
      rw [←mul_sum, hs t, mul_one]

/-- Approximation principle: no quantitative Fourier decay is needed for the
limiting readout if it is established on an L1-dense family of clocks. -/
theorem clock_l1_dense_transfer {F : Type*} (err : ℕ → F → ℝ) (d : F → F → ℝ)
    (target : F) (hd : ∀ ε:ℝ, 0<ε → ∃ approximant:F, d target approximant < ε ∧
      Tendsto (fun n => err n approximant) atTop (𝓝 0))
    (hn : ∀ n, 0≤err n target)
    (hstab : ∀ n g, err n target ≤ err n g+d target g) :
    Tendsto (fun n => err n target) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g,hg,ht⟩ := hd (ε/2) (by linarith)
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N,hN⟩ := ht (ε/2) (by linarith)
  refine ⟨N,fun n hn' => ?_⟩
  have h := hN n hn'
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (hn n)]
  rw [Real.dist_eq,sub_zero] at h
  linarith [hstab n g, le_abs_self (err n g)]

#print axioms weighted_readout_l1
#print axioms clock_l1_dense_transfer
end FractalTimeGrouping
