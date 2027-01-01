import FractalOverlapLower
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

/-! The outer-ball upper asymptotic squeeze with finite angular net and
two prior annuli. -/
noncomputable section
open Classical Finset Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace FractalOverlap
open FractalEmpirical FractalTest FractalMixture
variable {V Ω:Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]

variable (ν:Measure Ω) [IsProbabilityMeasure ν]
variable (p:Ω→V→ℝ) (u:V→ℝ)
variable (hm:∀ v,Measurable (fun ω=>p ω v))
variable (hn:∀ ω v,0≤p ω v) (hs:∀ ω,∑ v,p ω v=1)
variable (hu:∀ v,0<u v) (hus:∑ v,u v=1)
include hm hn hs hu hus

theorem overlap_upper_profile (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B)
    (T:Finset (V→ℝ)) (hT:∀ h∈T,h∈tangent u)
    (κ:ℝ) (hκ:0<κ) (hnet:∀ x∈tangent u,∃ h∈T,κ<dot h x)
    (d C A D r s b:ℝ) (hC:0<C) (hr:0<r) (hs':0<s)
    (hCA:C+ballScale V B*r≤A) (hCD:C+ballScale V B*s≤D) (hAD:A≤D)
    (hsmall:d/2<s^2/4) (hbt:d/2<b) (hbt':b<(κ*C)^2/2)
    (hlog:LogIndex (scaledPrior ν p u 1) d) (hrv:ScaleVariation ν p u d) :
    ∃ U:ℕ→ℝ, Tendsto U atTop (𝓝 (A^d)) ∧
      ∀ᶠ n in atTop,overlapRatio ν p u n≤U n := by
  let M:=scaledPrior ν p u 1
  let U:=fun n=> scaledPrior ν p u A n/M n+
    tailError V (Fin (n+2)) (r*radius n)*(scaledPrior ν p u D n/M n)+
    ((Fintype.card V:ℝ)*2)*((nreal n)^(-s^2/4)/M n)+
    (T.card:ℝ)*((nreal n)^(-b)/M n)
  have hA:0<A:=by
    have hscale:0<ballScale V B:=by unfold ballScale; positivity
    exact (show 0<C+ballScale V B*r by positivity).trans_le hCA
  have hD:0<D:=hA.trans_le hAD
  have htail:Tendsto (fun n=>tailError V (Fin (n+2)) (r*radius n)) atTop (𝓝 0) := by
    have ht:=scaled_power_zero ((Fintype.card V:ℝ)*2) (-r^2/4) (by nlinarith [sq_pos_of_pos hr])
    refine ht.congr fun n=>?_
    exact (tailError_power V r n).symm
  have h1:=htail.mul (hrv D hD)
  have h2: Tendsto (fun n=> (nreal n)^(-s^2/4)/M n) atTop (𝓝 0) := by
    simpa only [neg_div] using power_over_logIndex M d (s^2/4) hsmall hlog
  have h3:=power_over_logIndex M d b hbt hlog
  have hU:=(((hrv A hA).add h1).add (h2.const_mul ((Fintype.card V:ℝ)*2))).add (h3.const_mul (T.card:ℝ))
  simp only [zero_mul,mul_zero,add_zero] at hU
  refine ⟨U,hU,?_⟩
  have hrsmall:∀ᶠ n in atTop,r*radius n≤1/4:=(radius_mul_zero r).eventually (eventually_le_nhds (by norm_num))
  have hssmall:∀ᶠ n in atTop,s*radius n≤1/4:=(radius_mul_zero s).eventually (eventually_le_nhds (by norm_num))
  have hκsmall:∀ᶠ n in atTop,κ*(C*radius n)*B≤1 := by
    have ht:= (radius_mul_zero (κ*C*B)).eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [ht] with n hn'
    convert hn' using 1 <;> ring
  filter_upwards [hrsmall,hssmall,hκsmall,radial_tail_power κ C B b hbt',
    logIndex_eventually_pos M d hlog] with n hr' hs'' hκ' hpow hM
  have hcard:Fintype.card (Fin (n+2))≠0:=by simp
  have hCA':C*radius n+ballScale V B*(r*radius n)≤A*radius n:=by
    nlinarith [mul_le_mul_of_nonneg_right hCA (radius_pos n).le]
  have hCD':C*radius n+ballScale V B*(s*radius n)≤D*radius n:=by
    nlinarith [mul_le_mul_of_nonneg_right hCD (radius_pos n).le]
  have hmix:=mixture_inside_upper (K:=Fin (n+2)) ν p hm hn hs u hu B hB hb hcard
    (r*radius n) (s*radius n) (mul_pos hr (radius_pos n)) hr' (mul_pos hs' (radius_pos n)) hs''
    (A*radius n) (D*radius n) (C*radius n)
    (mul_le_mul_of_nonneg_right hAD (radius_pos n).le) hCA' hCD'
  have ht:=fisher_reference_tail (K:=Fin (n+2)) u hu hus T hT κ hκ hnet B hB.le hb hcard
    (C*radius n) (mul_pos hC (radius_pos n)) hκ'
  rw [nreal_cast_card] at ht
  have hmass:mass (K:=Fin (n+2)) u (empBall u (C*radius n))ᶜ ≤ (T.card:ℝ)*(nreal n)^(-b):=by
    have hset : (empBall (K:=Fin (n+2)) u (C*radius n))ᶜ=
      {w | C*radius n≤fisher u (fun v=>empirical v w) u}:=by ext w; simp [empBall,not_lt]
    rw [hset]
    exact ht.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hO:=overlap_test (K:=Fin (n+2)) ν p hm hn hs u (empBall u (C*radius n))
  have hbound:=hO.trans (add_le_add hmix hmass)
  rw [tailError_power V s n] at hbound
  change overlap (K:=Fin (n+2)) ν p u≤
      scaledPrior ν p u A n + tailError V (Fin (n+2)) (r*radius n)*scaledPrior ν p u D n+
      (Fintype.card V:ℝ)*2*(nreal n)^(-s^2/4)+(T.card:ℝ)*(nreal n)^(-b) at hbound
  have hh:=div_le_div_of_nonneg_right hbound hM.le
  unfold U overlapRatio
  simpa only [add_div,mul_div_assoc] using hh

#print axioms overlap_upper_profile
end FractalOverlap
