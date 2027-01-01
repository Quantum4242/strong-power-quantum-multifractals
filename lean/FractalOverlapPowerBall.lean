import FractalOverlapRegularVariation

/-! Physical small-ball power laws now imply the sharp mixture overlap,
with no extra log-index premise. Only their local volume geometry remains. -/
noncomputable section
open Classical Finset Filter MeasureTheory
open scoped Topology ENNReal
namespace FractalOverlap
open FractalMixture
variable {V Ω:Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]

theorem sharp_overlap_from_power_ball (ν:Measure Ω) [IsProbabilityMeasure ν]
    (p:Ω→V→ℝ) (hm:∀ v,Measurable (fun ω=>p ω v))
    (hn:∀ ω v,0≤p ω v) (hs:∀ ω,∑ v,p ω v=1)
    (u:V→ℝ) (hu:∀ v,0<u v) (hus:∑ v,u v=1)
    (d C:ℝ) (hd:0<d) (hC:0<C)
    (h:Tendsto (fun t=>priorMass ν p u t/t^d) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun n=>overlap (K:=Fin (n+2)) ν p u/scaledPrior ν p u (Real.sqrt d) n)
      atTop (𝓝 1) := by
  apply sharp_overlap_ratio ν p hm hn hs u hu hus d hd
  · change LogIndex (fun n=>priorMass ν p u (1*radius n)) d
    simpa only [one_mul] using logIndex_of_pure_power (priorMass ν p u) d C hC h
  · exact scale_of_pure_power (priorMass ν p u) d C hC h

#print axioms sharp_overlap_from_power_ball
end FractalOverlap
