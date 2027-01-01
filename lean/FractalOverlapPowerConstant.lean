import FractalOverlapPowerBall
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalOverlap
open FractalMixture
variable {V Ω:Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]

/-- The sharp prefactor for a pure-power small-ball mass, with the radius
scale separated from the geometric constant. -/
theorem overlap_power_constant (ν:Measure Ω) [IsProbabilityMeasure ν]
    (p:Ω→V→ℝ) (hm:∀ v,Measurable (fun ω=>p ω v))
    (hn:∀ ω v,0≤p ω v) (hs:∀ ω,∑ v,p ω v=1)
    (u:V→ℝ) (hu:∀ v,0<u v) (hus:∑ v,u v=1)
    (d C:ℝ) (hd:0<d) (hC:0<C)
    (h:Tendsto (fun t=>priorMass ν p u t/t^d) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun n=>overlap (K:=Fin (n+2)) ν p u/(radius n)^d)
      atTop (𝓝 (C*(Real.sqrt d)^d)) := by
  let a:=Real.sqrt d
  let M:=priorMass ν p u
  have ha:0<a:=Real.sqrt_pos.2 hd
  have har:Tendsto (fun n=>a*radius n) atTop (𝓝[>] 0):=
    tendsto_nhdsWithin_iff.2 ⟨radius_mul_zero a,Eventually.of_forall (fun n=>mul_pos ha (radius_pos n))⟩
  have hM:=h.comp har
  have hPos:∀ᶠ n in atTop,0<M (a*radius n):=by
    filter_upwards [hM.eventually (eventually_gt_nhds hC)] with n hn
    change 0<M (a*radius n)/(a*radius n)^d at hn
    exact (div_pos_iff.mp hn).resolve_right (fun h=>not_lt_of_gt (Real.rpow_pos_of_pos (mul_pos ha (radius_pos n)) d) h.2) |>.1
  have ht: Tendsto (fun n=>M (a*radius n)/(radius n)^d) atTop (𝓝 (C*a^d)):=by
    apply (hM.mul_const (a^d)).congr
    intro n
    change M (a*radius n)/(a*radius n)^d*a^d=_
    rw [Real.mul_rpow ha.le (radius_pos n).le]
    field_simp [(Real.rpow_pos_of_pos ha d).ne', (Real.rpow_pos_of_pos (radius_pos n) d).ne']
  have hsharp:=sharp_overlap_from_power_ball ν p hm hn hs u hu hus d C hd hC h
  have hresult:=hsharp.mul ht
  rw [one_mul] at hresult
  apply hresult.congr'
  filter_upwards [hPos] with n hn
  change overlap (K:=Fin (n+2)) ν p u/M (a*radius n) *
      (M (a*radius n)/(radius n)^d)=_
  field_simp [hn.ne']
#print axioms overlap_power_constant
end FractalOverlap
