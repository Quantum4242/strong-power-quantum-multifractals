import FractalOverlapRVFull
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalOverlap
open FractalMixture
variable {V Ω:Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]

/-- The RV hypothesis forces eventual positive ball masses (the ratio
at multiplier 1 tends to 1). Thus no independent positivity condition
is required for the finite-alphabet mixture theorem. -/
theorem overlap_regular_variation (ν:Measure Ω) [IsProbabilityMeasure ν]
    (p:Ω→V→ℝ) (hm:∀ v,Measurable (fun ω=>p ω v))
    (hn:∀ ω v,0≤p ω v) (hs:∀ ω,∑ v,p ω v=1)
    (u:V→ℝ) (hu:∀ v,0<u v) (hus:∑ v,u v=1)
    (d:ℝ) (hd:0<d)
    (h:RVAtZero (priorMass ν p u) d) :
    Tendsto (fun n=>overlap (K:=Fin (n+2)) ν p u/scaledPrior ν p u (Real.sqrt d) n)
      atTop (𝓝 1) := by
  apply sharp_overlap_from_rv ν p hm hn hs u hu hus d hd _ h
  have hh:=h 1 zero_lt_one
  simp only [one_mul,Real.one_rpow] at hh
  filter_upwards [hh.eventually (eventually_gt_nhds zero_lt_one)] with t ht
  have hn:0≤priorMass ν p u t:=ENNReal.toReal_nonneg
  by_contra hp
  have hz:priorMass ν p u t=0:=le_antisymm (not_lt.mp hp) hn
  simp [hz] at ht
#print axioms overlap_regular_variation
end FractalOverlap
