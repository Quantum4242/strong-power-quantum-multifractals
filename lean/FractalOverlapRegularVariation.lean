import FractalOverlapSharp

/-! Transfer ordinary right-hand regular variation and explicit small-ball
power asymptotics to the certified sharp overlap endpoint. -/
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalOverlap

lemma radius_right_zero : Tendsto radius atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨radius_zero,?_⟩
  exact Eventually.of_forall radius_pos

def RVAtZero (M:ℝ→ℝ) (d:ℝ) : Prop :=
  ∀ a>0,Tendsto (fun t=>M (a*t)/M t) (𝓝[>] 0) (𝓝 (a^d))

lemma scale_rv (M:ℝ→ℝ) (d:ℝ) (h:RVAtZero M d) :
    ∀ a>0,Tendsto (fun n=>M (a*radius n)/M (1*radius n)) atTop (𝓝 (a^d)) := by
  intro a ha
  simpa [Function.comp_def] using (h a ha).comp radius_right_zero

lemma log_nreal_top : Tendsto (fun n=>Real.log (nreal n)) atTop atTop :=
  Real.tendsto_log_atTop.comp nreal_atTop

lemma log_radius_ratio : Tendsto (fun n=>Real.log (radius n)/Real.log (nreal n)) atTop (𝓝 (-1/2)) := by
  have h : Tendsto (fun t:ℝ=>Real.log t/t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hh:=h.comp log_nreal_top
  have hh':=hh.sub (tendsto_const_nhds (x:=(1:ℝ)))
  have ht:=hh'.div_const 2
  norm_num at ht
  rw [show -(1/2:ℝ)= -1/2 by ring] at ht
  refine ht.congr fun n=>?_
  have hp:0<Real.log (nreal n):=Real.log_pos (nreal_gt_one n)
  unfold radius
  rw [Real.log_sqrt (div_nonneg hp.le (nreal_pos n).le),Real.log_div hp.ne' (nreal_pos n).ne']
  change (Real.log (Real.log (nreal n))/Real.log (nreal n)-1)/2=_
  field_simp

lemma logIndex_of_logratio (M:ℕ→ℝ) (d:ℝ)
    (hp:∀ᶠ n in atTop,0<M n)
    (h:Tendsto (fun n=>Real.log (M n)/Real.log (nreal n)) atTop (𝓝 (-d/2))) :
    LogIndex M d := by
  intro ε hε
  have h₁:=h.eventually (eventually_gt_nhds (show -d/2-ε < -d/2 by linarith))
  have h₂:=h.eventually (eventually_lt_nhds (show -d/2 < -d/2+ε by linarith))
  filter_upwards [hp,h₁,h₂] with n hpos hlo hhi
  have hL:0<Real.log (nreal n):=Real.log_pos (nreal_gt_one n)
  constructor
  · rw [Real.rpow_def_of_pos (nreal_pos n),←Real.exp_log hpos,Real.exp_le_exp]
    simpa [mul_comm] using ((lt_div_iff₀ hL).mp hlo).le
  · rw [Real.rpow_def_of_pos (nreal_pos n),←Real.exp_log hpos,Real.exp_le_exp]
    rw [div_lt_iff₀ hL] at hhi
    simpa [mul_comm] using hhi.le

/-- Explicit pure-power sublevel asymptotics imply the log-index hypothesis.
This already covers the target C4/C5 power-law cases once their local
volumes are certified. -/
lemma logIndex_of_pure_power (M:ℝ→ℝ) (d C:ℝ) (hC:0<C)
    (h:Tendsto (fun t=>M t/t^d) (𝓝[>] 0) (𝓝 C)) :
    LogIndex (fun n=>M (radius n)) d := by
  have ht:=h.comp radius_right_zero
  have hp:∀ᶠ n in atTop,0<M (radius n) := by
    filter_upwards [ht.eventually (eventually_gt_nhds hC)] with n hn
    have hh:0<M (radius n)/(radius n)^d:=hn
    exact (div_pos_iff.mp hh).resolve_right (fun h=>not_lt_of_gt (Real.rpow_pos_of_pos (radius_pos n) d) h.2) |>.1
  have hlog : Tendsto (fun n=>Real.log (M (radius n)/(radius n)^d)) atTop (𝓝 (Real.log C)) :=
    (Real.continuousAt_log hC.ne').tendsto.comp ht
  have hz:=hlog.div_atTop log_nreal_top
  have hr:=log_radius_ratio.const_mul d
  have hsum:=hz.add hr
  rw [zero_add] at hsum
  have hfin:Tendsto (fun n=>Real.log (M (radius n))/Real.log (nreal n)) atTop (𝓝 (-d/2)) := by
    rw [show d*(-1/2)= -d/2 by ring] at hsum
    apply hsum.congr'
    filter_upwards [hp] with n hn
    change Real.log (M (radius n)/(radius n)^d)/Real.log (nreal n)+
      d*(Real.log (radius n)/Real.log (nreal n))=_
    rw [Real.log_div hn.ne' (Real.rpow_pos_of_pos (radius_pos n) d).ne',
      Real.log_rpow (radius_pos n)]
    ring
  exact logIndex_of_logratio _ d hp hfin

lemma scale_of_pure_power (M:ℝ→ℝ) (d C:ℝ) (hC:0<C)
    (h:Tendsto (fun t=>M t/t^d) (𝓝[>] 0) (𝓝 C)) :
    ∀ a>0,Tendsto (fun n=>M (a*radius n)/M (1*radius n)) atTop (𝓝 (a^d)) := by
  intro a ha
  have ht : Tendsto (fun n=> a*radius n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨radius_mul_zero a,Eventually.of_forall (fun n=>mul_pos ha (radius_pos n))⟩
  have h1:=h.comp ht
  have h2:=h.comp radius_right_zero
  have h3: Tendsto (fun n=>(M (a*radius n)/(a*radius n)^d)/(M (radius n)/(radius n)^d)) atTop (𝓝 1) := by
    change Tendsto ((fun n=>M (a*radius n)/(a*radius n)^d)/(fun n=>M (radius n)/(radius n)^d)) atTop (𝓝 1)
    simpa [Function.comp_def,hC.ne'] using h1.div h2 hC.ne'
  have h4:=h3.mul_const (a^d)
  rw [one_mul] at h4
  refine h4.congr fun n=>?_
  rw [one_mul, Real.mul_rpow ha.le (radius_pos n).le]
  have hpos : (radius n)^d≠0:=(Real.rpow_pos_of_pos (radius_pos n) d).ne'
  have hapos : a^d≠0:=(Real.rpow_pos_of_pos ha d).ne'
  by_cases hm:M (radius n)=0
  · simp [hm]
  · field_simp

#print axioms scale_of_pure_power
#print axioms radius_right_zero
#print axioms scale_rv
#print axioms log_radius_ratio
#print axioms logIndex_of_logratio
#print axioms logIndex_of_pure_power
end FractalOverlap
