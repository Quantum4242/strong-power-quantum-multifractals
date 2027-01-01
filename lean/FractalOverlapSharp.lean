import FractalOverlapUpper
import FractalOverlapSqueeze
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

/-! Actual sharp overlap endpoint, conditional solely on the small-ball
scaling and log-index conditions. All finite probabilistic estimates are
certified rather than assumed. -/
noncomputable section
open Classical Finset Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace FractalOverlap
open FractalEmpirical FractalTest FractalMixture
variable {V Ω:Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
variable (ν:Measure Ω) [IsProbabilityMeasure ν]
variable (p:Ω→V→ℝ) (hm:∀ v,Measurable (fun ω=>p ω v))
variable (hn:∀ ω v,0≤p ω v) (hs:∀ ω,∑ v,p ω v=1)
variable (u:V→ℝ) (hu:∀ v,0<u v) (hus:∑ v,u v=1)
include hm hn hs hu hus

theorem sharp_overlap_profile (d:ℝ) (hd:0<d)
    (hlog:LogIndex (scaledPrior ν p u 1) d) (hrv:ScaleVariation ν p u d) :
    Tendsto (overlapRatio ν p u) atTop (𝓝 ((Real.sqrt d)^d)) := by
  let B:=1+∑ v:V,1/Real.sqrt (u v)
  have hB:0<B:=by unfold B; positivity
  have hb (v:V):1/Real.sqrt (u v)≤B := by
    unfold B
    have h:=single_le_sum (f:=fun v:V=>1/Real.sqrt (u v))
      (fun v _=>by positivity) (mem_univ v)
    linarith
  have hsqrt:0<Real.sqrt d:=Real.sqrt_pos.mpr hd
  have hs2:=Real.sq_sqrt hd.le
  have hscale:0<ballScale V B:=by unfold ballScale; positivity
  apply radius_value_squeeze d hd (overlapRatio ν p u)
  · intro a ha ha'
    let c:ℝ:=(a+Real.sqrt d)/2
    have hac:a<c:=by unfold c; linarith
    have hc:0<c:=ha.trans hac
    have hcs:c<Real.sqrt d:=by unfold c; linarith
    have hc2:c^2<d:=by nlinarith
    let δ:ℝ:=(1-c^2/d)/2
    have hδ:0<δ:=by unfold δ; have h: c^2/d<1:=(div_lt_one hd).2 hc2; linarith
    have hδ':δ<1:=by
      unfold δ
      have hh:0≤c^2/d:=by positivity
      linarith
    have hsub:c^2/(2*(1-δ))<d/2:=by
      apply (div_lt_iff₀ (by linarith : 0<2*(1-δ))).2
      have he:d*δ=(d-c^2)/2:=by unfold δ; field_simp
      nlinarith
    let A:=c+2*B*(1+Real.sqrt d)
    have hA:c≤A:=by
      unfold A
      have hh:0≤2*B*(1+Real.sqrt d):=by positivity
      linarith
    have hsep: c^2/(2*(1-δ)) < (A-c)^2/(4*B^2) := by
      apply hsub.trans
      apply (lt_div_iff₀ (by positivity : 0<4*B^2)).2
      have he : A-c=2*B*(1+Real.sqrt d):=by unfold A; ring
      rw [he]
      have hf: d/2<(1+Real.sqrt d)^2:=by nlinarith
      nlinarith [mul_lt_mul_of_pos_right hf (show 0<4*B^2 by positivity)]
    exact overlap_lower_profile ν p u hm hn hs hu hus B hB hb d a c A δ ha hac hA hδ hδ' hsub hsep hlog hrv
  · intro A hA
    let C:ℝ:=(A+Real.sqrt d)/2
    have hCs:Real.sqrt d<C:=by unfold C; linarith
    have hCA:C<A:=by unfold C; linarith
    have hC:0<C:=hsqrt.trans hCs
    let κ:ℝ:=(1+Real.sqrt d/C)/2
    have hκ:0<κ:=by unfold κ; positivity
    have hκ':κ<1:=by unfold κ; have h:Real.sqrt d/C<1:=(div_lt_one hC).2 hCs; linarith
    obtain ⟨T,hT,hnet⟩:=finite_tangent_net u κ hκ'
    have hkC:Real.sqrt d<κ*C := by unfold κ; field_simp; nlinarith
    have hk2:d<(κ*C)^2:=by nlinarith
    let b:ℝ:=(d/2+(κ*C)^2/2)/2
    have hb1:d/2<b:=by unfold b; linarith
    have hb2:b<(κ*C)^2/2:=by unfold b; linarith
    let r:ℝ:=(A-C)/(2*ballScale V B)
    have hr:0<r:=div_pos (sub_pos.mpr hCA) (by positivity)
    let s:ℝ:=2+2*Real.sqrt d
    have hs':0<s:=by unfold s; positivity
    let D:ℝ:=A+C+ballScale V B*s
    have hCAR:C+ballScale V B*r≤A:=by
      have he:ballScale V B*r=(A-C)/2:=by
        unfold r; field_simp
      rw [he]; linarith
    have hCD:C+ballScale V B*s≤D:=by unfold D; linarith [hsqrt]
    have hAD:A≤D:=by unfold D; linarith [mul_nonneg hscale.le hs'.le]
    have hsmall:d/2<s^2/4:=by unfold s; nlinarith
    exact overlap_upper_profile ν p u hm hn hs hu hus B hB hb T hT κ hκ hnet
      d C A D r s b hC hr hs' hCAR hCD hAD hsmall hb1 hb2 hlog hrv

theorem sharp_overlap_ratio (d:ℝ) (hd:0<d)
    (hlog:LogIndex (scaledPrior ν p u 1) d) (hrv:ScaleVariation ν p u d) :
    Tendsto (fun n=>overlap (K:=Fin (n+2)) ν p u/scaledPrior ν p u (Real.sqrt d) n) atTop (𝓝 1) := by
  have h1:=sharp_overlap_profile ν p hm hn hs u hu hus d hd hlog hrv
  have h2:=hrv (Real.sqrt d) (Real.sqrt_pos.mpr hd)
  have hc:0<(Real.sqrt d)^d:=Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hd) _
  have h3:=h1.div h2 hc.ne'
  rw [div_self hc.ne'] at h3
  apply h3.congr'
  filter_upwards [logIndex_eventually_pos _ _ hlog] with n hn'
  unfold overlapRatio
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hn'.ne' _ _

#print axioms sharp_overlap_profile
#print axioms sharp_overlap_ratio
end FractalOverlap
