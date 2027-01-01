import FractalOverlapScale
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

/-! The inner-ball lower asymptotic squeeze, proving the minimum equals the
physical mixture uniformly on every strictly subcritical Fisher ball. -/
noncomputable section
open Classical Finset Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace FractalOverlap
open FractalEmpirical FractalTest FractalMixture
variable {V Ω:Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]

variable (ν:Measure Ω) [IsProbabilityMeasure ν]
variable (p:Ω→V→ℝ) (u:V→ℝ)
def scaledPrior (a:ℝ) (n:ℕ) := priorMass ν p u (a*radius n)
def overlapRatio (n:ℕ) :=
  overlap (K:=Fin (n+2)) ν p u/scaledPrior ν p u 1 n

def ScaleVariation (d:ℝ) : Prop :=
  ∀ a>0, Tendsto (fun n=>scaledPrior ν p u a n/scaledPrior ν p u 1 n) atTop (𝓝 (a^d))

variable (hm:∀ v,Measurable (fun ω=>p ω v))
variable (hn:∀ ω v,0≤p ω v) (hs:∀ ω,∑ v,p ω v=1)
variable (hu:∀ v,0<u v) (hus:∑ v,u v=1)
include hm hn hs hu hus

theorem inner_likelihood_eventually (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B)
    (d c A δ:ℝ) (hc:0<c) (hA:c≤A) (hδ:0<δ) (hδ':δ<1)
    (hsub:c^2/(2*(1-δ))<d/2) (hsep:c^2/(2*(1-δ))<(A-c)^2/(4*B^2))
    (hlog:LogIndex (scaledPrior ν p u 1) d) (hrv:ScaleVariation ν p u d) :
    ∀ᶠ n in atTop, ∀ w:Fin (n+2)→V,w∈empBall u (c*radius n)→
        mixture ν p w≤prob u w := by
  let k:=c^2/(2*(1-δ))
  let s:=(A-c)^2/(4*B^2)
  have hAs:0<A:=hc.trans_le hA
  have ht0:=power_times_logIndex (scaledPrior ν p u 1) d k hsub hlog
  have htr:=hrv A hAs
  have ht1:=ht0.mul htr
  rw [zero_mul] at ht1
  have ht2 : Tendsto (fun n=>(nreal n)^k*scaledPrior ν p u A n) atTop (𝓝 0) := by
    apply ht1.congr'
    filter_upwards [logIndex_eventually_pos _ _ hlog] with n hn'
    change (nreal n)^k * scaledPrior ν p u 1 n * (scaledPrior ν p u A n / scaledPrior ν p u 1 n)=_
    field_simp [ne_of_gt hn']
  have ht3: Tendsto (fun n=>(nreal n)^k*(nreal n)^(-s)) atTop (𝓝 0) := by
    have h:=power_zero (k-s) (by show k-s<0; linarith [hsep])
    refine h.congr (fun n=>?_); rw [←Real.rpow_add (nreal_pos n),sub_eq_add_neg]
  have ht4:=ht2.add ht3
  rw [add_zero] at ht4
  have he : ∀ᶠ n in atTop, (nreal n)^k*(scaledPrior ν p u A n+(nreal n)^(-s))≤1 := by
    filter_upwards [ht4.eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num))] with n hn'
    simpa [mul_add] using hn'
  have hδev := (radius_mul_zero (B*c)).eventually (eventually_le_nhds hδ)
  filter_upwards [he,hδev] with n hn' hnδ
  intro w hw
  have hcard:Fintype.card (Fin (n+2))≠0:=by simp
  have hres:=mixture_likelihood_bound ν p hm hn hs u hu hus B hB hb
    (c*radius n) (A*radius n) δ (mul_pos hc (radius_pos n))
    (mul_le_mul_of_nonneg_right hA (radius_pos n).le) (by simpa [mul_assoc] using hnδ) hδ' w hcard hw
  rw [kinetic_power,separation_power,←scaledPrior] at hres
  rw [neg_div] at hres
  change _≤prob u w*(nreal n)^k*(scaledPrior ν p u A n+(nreal n)^(-s)) at hres
  have hu0:=prob_nonneg u (fun v=>(hu v).le) w
  exact hres.trans (by rw [mul_assoc]; nlinarith [mul_le_mul_of_nonneg_left hn' hu0])

/-- For any inner radius a<c with c subcritical, the actual overlap has a
certified asymptotic lower envelope converging to a^d. -/
theorem overlap_lower_profile (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B)
    (d a c A δ:ℝ) (ha:0<a) (hac:a<c) (hA:c≤A)
    (hδ:0<δ) (hδ':δ<1)
    (hsub:c^2/(2*(1-δ))<d/2) (hsep:c^2/(2*(1-δ))<(A-c)^2/(4*B^2))
    (hlog:LogIndex (scaledPrior ν p u 1) d) (hrv:ScaleVariation ν p u d) :
    ∃ L:ℕ→ℝ, Tendsto L atTop (𝓝 (a^d)) ∧
      ∀ᶠ n in atTop,L n≤overlapRatio ν p u n := by
  let r:ℝ:=(c-a)/ballScale V B
  have hscale:0<ballScale V B:=by unfold ballScale; positivity
  have hr:0<r:=div_pos (sub_pos.mpr hac) hscale
  let L:=fun n=>(1-tailError V (Fin (n+2)) (r*radius n))*
    (scaledPrior ν p u a n/scaledPrior ν p u 1 n)
  have htail:Tendsto (fun n=>tailError V (Fin (n+2)) (r*radius n)) atTop (𝓝 0) := by
    have ht:=scaled_power_zero ((Fintype.card V:ℝ)*2) (-r^2/4) (by nlinarith [sq_pos_of_pos hr])
    refine ht.congr fun n=>?_
    exact (tailError_power V r n).symm
  have h1:= (tendsto_const_nhds (x:=(1:ℝ))).sub htail
  have hL:=h1.mul (hrv a ha)
  simp only [sub_zero,one_mul] at hL
  refine ⟨L,hL,?_⟩
  have hev:=inner_likelihood_eventually ν p u hm hn hs hu hus B hB hb d c A δ (ha.trans hac) hA hδ hδ' hsub hsep hlog hrv
  have hrsmall:∀ᶠ n in atTop,r*radius n≤1/4:= (radius_mul_zero r).eventually (eventually_le_nhds (by norm_num))
  filter_upwards [hev,hrsmall,logIndex_eventually_pos _ _ hlog] with n hn' hr' hmpos
  have hcard:Fintype.card (Fin (n+2))≠0:=by simp
  have hR:a*radius n+ballScale V B*(r*radius n)≤c*radius n := by
    unfold r
    field_simp
    apply le_of_eq
    ring
  have hl:=mixture_inside_lower (K:=Fin (n+2)) ν p hm hn hs u hu B hB hb hcard
    (r*radius n) (mul_pos hr (radius_pos n)) hr' (a*radius n) (c*radius n) hR
  have hm:=overlap_ball_lower (K:=Fin (n+2)) ν p hm hn hs u (fun v=>(hu v).le) (c*radius n) hn'
  have hh:=div_le_div_of_nonneg_right (hl.trans hm) hmpos.le
  unfold L overlapRatio
  rw [mul_div_assoc] at hh
  exact hh

#print axioms inner_likelihood_eventually
#print axioms overlap_lower_profile
end FractalOverlap
