import FractalOverlapRVLog
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalOverlap
open FractalMixture

lemma exp_neg_right_zero : Tendsto (fun t:ℝ=>Real.exp (-t)) atTop (𝓝[>] 0):=
  tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_neg_atTop_nhds_zero,Eventually.of_forall fun t=>Real.exp_pos _⟩

lemma logIndex_of_rv (M:ℝ→ℝ) (d:ℝ) (hm:Monotone M)
    (hp:∀ᶠ t in 𝓝[>] 0,0<M t) (h:RVAtZero M d) :
    LogIndex (fun n=>M (radius n)) d := by
  let f:=fun t:ℝ=>Real.log (M (Real.exp (-t)))
  have hp':∀ᶠ t:ℝ in atTop,0<M (Real.exp (-t)):=exp_neg_right_zero.eventually hp
  obtain ⟨T,hT⟩:= eventually_atTop.1 hp'
  have hanti:AntitoneOn f (Ici T):=by
    intro x hx y hy hxy
    dsimp [f]
    exact Real.log_le_log (hT y hy) (hm (Real.exp_le_exp.2 (neg_le_neg hxy)))
  have hstep : Tendsto (fun t=>f (t+1)-f t) atTop (𝓝 (-d)) := by
    have hh:= (h (Real.exp (-1)) (Real.exp_pos _)).comp exp_neg_right_zero
    have hR:Tendsto (fun t:ℝ=>M (Real.exp (-(t+1)))/M (Real.exp (-t))) atTop (𝓝 (Real.exp (-d))) :=by
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,show (-1:ℝ)*d= -d by ring] at hh
      apply hh.congr
      intro t
      change M (Real.exp (-1)*Real.exp (-t))/M (Real.exp (-t))=_
      rw [←Real.exp_add,show -1 + -t = -(t+1) by ring]
    have hl := (Real.continuousAt_log (Real.exp_pos (-d)).ne').tendsto.comp hR
    rw [Real.log_exp] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    change Real.log (M (Real.exp (-(t+1)))/M (Real.exp (-t)))=_
    rw [Real.log_div (hT (t+1) (by linarith)).ne' (hT t ht).ne']
  have hs:=logSlope_of_increment f (-d) ⟨T,hanti⟩ hstep
  have ht:Tendsto (fun n=> -Real.log (radius n)) atTop atTop:=
    tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp radius_right_zero)
  have hh:=(hs.comp ht).neg
  rw [neg_neg] at hh
  have hr:Tendsto (fun n=>Real.log (M (radius n))/Real.log (radius n)) atTop (𝓝 d):=by
    apply hh.congr
    intro n
    change -(Real.log (M (Real.exp (-(-Real.log (radius n)))))/(-Real.log (radius n)))=_
    rw [neg_neg,Real.exp_log (radius_pos n)]
    ring
  have ht':=(hr.mul log_radius_ratio)
  rw [show d*(-1/2)= -d/2 by ring] at ht'
  apply logIndex_of_logratio (fun n=>M (radius n)) d (radius_right_zero.eventually hp)
  apply ht'.congr'
  have hz:∀ᶠ n:ℕ in atTop,Real.log (radius n)<0:=
    (Real.tendsto_log_nhdsGT_zero.comp radius_right_zero).eventually (eventually_lt_atBot 0)
  filter_upwards [hz] with n hn
  change Real.log (M (radius n))/Real.log (radius n)*(Real.log (radius n)/Real.log (nreal n))=_
  field_simp [hn.ne]

variable {V Ω:Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]

theorem sharp_overlap_from_rv (ν:Measure Ω) [IsProbabilityMeasure ν]
    (p:Ω→V→ℝ) (hm:∀ v,Measurable (fun ω=>p ω v))
    (hn:∀ ω v,0≤p ω v) (hs:∀ ω,∑ v,p ω v=1)
    (u:V→ℝ) (hu:∀ v,0<u v) (hus:∑ v,u v=1)
    (d:ℝ) (hd:0<d)
    (hp:∀ᶠ t in 𝓝[>] 0,0<priorMass ν p u t)
    (h:RVAtZero (priorMass ν p u) d) :
    Tendsto (fun n=>overlap (K:=Fin (n+2)) ν p u/scaledPrior ν p u (Real.sqrt d) n)
      atTop (𝓝 1) := by
  apply sharp_overlap_ratio ν p hm hn hs u hu hus d hd
  · change LogIndex (fun n=>priorMass ν p u (1*radius n)) d
    simp only [one_mul]
    apply logIndex_of_rv _ d _ hp h
    intro a b hab
    unfold priorMass Measure.real
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (priorBall_mono u p hab))
  · exact scale_rv _ d h

#print axioms logIndex_of_rv
#print axioms sharp_overlap_from_rv
end FractalOverlap
