import FractalMixtureLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A reusable zero-atom criterion for invariant compact phase laws. It
uses isolated zeros and Haar translation invariance, not a density or
a dimension assumption on the phase space. -/
noncomputable section
open MeasureTheory Filter Set Classical
open scoped Topology ENNReal
namespace FractalNoAtom
variable {G:Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
variable (μ:Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem measure_zero_of_eventual_escape (E:Set G) (hE:MeasurableSet E)
    (s:ℕ→G) (hmiss:∀ g, ∀ᶠ n in atTop,s n*g∉E) : μ E=0 := by
  let f : G→ℝ := E.indicator (fun _=>1)
  have hf : Measurable f := measurable_const.indicator hE
  have ht : Tendsto (fun n:ℕ=>∫ g,f (s n*g) ∂μ) atTop (𝓝 (∫ _g:G,(0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=> (1:ℝ))
    · intro n
      exact (hf.comp (measurable_const_mul _)).aestronglyMeasurable
    · exact integrable_const 1
    · intro n
      exact Eventually.of_forall (fun g=>by by_cases h:s n*g∈E <;> simp [f,h])
    · exact Eventually.of_forall (fun g=>by
        apply (tendsto_const_nhds : Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0)).congr'
        filter_upwards [hmiss g] with n hn
        simp [f,hn])
  simp_rw [integral_mul_left_eq_self (μ:=μ) f,integral_zero] at ht
  have h : (∫ g,f g ∂μ)=0 := tendsto_nhds_unique tendsto_const_nhds ht
  have he : μ.real E=0 := by
    unfold f at h
    simpa [integral_indicator_const (1:ℝ) hE] using h
  exact (measureReal_eq_zero_iff (measure_ne_top μ E)).mp he

/-- If every orbit has some genuine real analytic witness that vanishes
on the target, but is nonzero somewhere, the target has Haar measure zero.
A single deterministic null sequence of time shifts suffices. -/
theorem analytic_orbits_null (E:Set G) (hE:MeasurableSet E)
    (φ:ℝ→G)
    (hw:∀ g,∃ F:ℝ→ℝ, AnalyticOnNhd ℝ F univ ∧
        (∃ t,F t≠0) ∧ ∀ t,φ t*g∈E → F t=0) : μ E=0 := by
  let r : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
  have h_r : Tendsto r atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun n:ℕ=>((n:ℝ)+1)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa [r,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp ht
    · exact Eventually.of_forall (fun n=>Set.mem_compl_singleton_iff.mpr (ne_of_gt (by dsimp [r]; positivity)))
  apply measure_zero_of_eventual_escape μ E hE (fun n=>φ (r n))
  intro g
  obtain ⟨F,hF,⟨t,ht⟩,hvanish⟩:=hw g
  have hnot : ¬∀ᶠ z in 𝓝 (0:ℝ),F z=0 := by
    intro hzero
    have hh := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ (0:ℝ)) hzero
    exact ht (hh (mem_univ t))
  have hne := ((hF 0 (mem_univ 0)).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot
  filter_upwards [h_r.eventually hne] with n hn
  exact fun he=>hn (hvanish (r n) he)

#print axioms measure_zero_of_eventual_escape
#print axioms analytic_orbits_null
end FractalNoAtom
