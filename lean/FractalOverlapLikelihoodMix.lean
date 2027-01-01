import FractalOverlapLikelihood

/-! Integration of the certified local likelihood envelope. The radius
separation estimate is obtained from the Fisher triangle inequality, so
the prior may have arbitrary singular support. -/
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalOverlap
open FractalEmpirical FractalTest FractalMixture
variable {V K Ω:Type*} [Fintype V] [DecidableEq V] [Fintype K] [MeasurableSpace Ω]

lemma fisher_controls_relative (u q:V→ℝ) (hu:∀ v,0<u v)
    (B:ℝ) (hb:∀ v,1/Real.sqrt (u v)≤B) (v:V) :
    |q v/u v-1|≤B*fisher u q u := by
  have hcoord:=coord_sq_le (delta u q u) v
  rw [←euNorm_sq] at hcoord
  have h0:|delta u q u v|≤fisher u q u:=by
    have h1:=fisher_nonneg u q u
    change delta u q u v^2≤fisher u q u^2 at hcoord
    nlinarith [sq_abs (delta u q u v),abs_nonneg (delta u q u v)]
  have he:q v/u v-1=delta u q u v/Real.sqrt (u v) := by
    unfold delta
    rw [div_div,←pow_two,Real.sq_sqrt (hu v).le]
    have h: u v≠0:=(hu v).ne'
    field_simp
  rw [he,abs_div,abs_of_pos (Real.sqrt_pos.2 (hu v))]
  calc
    _≤fisher u q u/Real.sqrt (u v):=div_le_div_of_nonneg_right h0 (Real.sqrt_nonneg _)
    _≤B*fisher u q u:=by
      rw [div_eq_mul_inv,mul_comm B]
      simp only [one_div] at hb
      exact mul_le_mul_of_nonneg_left (hb v) (fisher_nonneg _ _ _)

lemma fisher_ball_all_positive (u q:V→ℝ) (hu:∀ v,0<u v)
    (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B)
    (R δ:ℝ) (hR:fisher u q u≤R) (hd:B*R≤δ) (hd':δ<1) (v:V) :
    0<q v := by
  have hh:|q v/u v-1|≤δ:=(fisher_controls_relative u q hu B hb v).trans
    ((mul_le_mul_of_nonneg_left hR hB.le).trans hd)
  have hq:0<q v/u v:=by linarith [(abs_le.mp hh).1]
  exact (div_pos_iff.mp hq).resolve_right (fun h=>not_lt_of_gt (hu v) h.2) |>.1

def kineticEnvelope (K:Type*) [Fintype K] (R δ:ℝ) :=
    Real.exp ((Fintype.card K:ℝ)*(R^2/(2*(1-δ))))
def separationEnvelope (K:Type*) [Fintype K] (A R B:ℝ) :=
    Real.exp (-(Fintype.card K:ℝ)*(A-R)^2/(4*B^2))

/-- For every output in a strict Fisher ball, finite likelihood envelope
integrated against the actual prior. This is the lower-squeeze likelihood
estimate in the paper. -/
theorem mixture_likelihood_bound (ν:Measure Ω) [IsProbabilityMeasure ν]
    (p:Ω→V→ℝ) (hm:∀ v,Measurable (fun ω=>p ω v))
    (hn:∀ ω v,0≤p ω v) (hs:∀ ω,∑ v,p ω v=1)
    (u:V→ℝ) (hu:∀ v,0<u v) (hus:∑ v,u v=1)
    (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B)
    (R A δ:ℝ) (hr:0<R) (hAR:R≤A) (hd:B*R≤δ) (hd':δ<1)
    (w:K→V) (hk:Fintype.card K≠0) (hw:w∈empBall u R) :
    mixture ν p w≤prob u w*kineticEnvelope K R δ*
      (priorMass ν p u A+separationEnvelope K A R B) := by
  let q:V→ℝ:=fun v=>empirical v w
  let E:=priorBall u p A
  let k:=kineticEnvelope K R δ
  let e:=separationEnvelope K A R B
  let c:=prob u w*k
  have hR:fisher u q u≤R:=(show fisher u q u<R from hw).le
  have hq:∀ v,0<q v:=fisher_ball_all_positive u q hu B hB hb R δ hR hd hd'
  have hδ:0≤δ:= (mul_nonneg hB.le hr.le).trans hd
  have hrel (v:V):|q v/u v-1|≤δ :=
    (fisher_controls_relative u q hu B hb v).trans
      ((mul_le_mul_of_nonneg_left hR hB.le).trans hd)
  have hpos:0<prob u w:=prod_pos fun i _=>hu (w i)
  have hc:0≤c:=mul_nonneg hpos.le (Real.exp_pos _).le
  have he:0≤e:=(Real.exp_pos _).le
  have hE:MeasurableSet E:=priorBall_measurable u p hm A
  have hpoint (ω:Ω):prob (p ω) w≤ c*(E.indicator (fun _=>(1:ℝ)) ω+e) := by
    have hL:=likelihood_upper u (p ω) hu (hn ω) hus (hs ω) w hk hq δ hδ hd' hrel B hB hb
    have hbase : (fisher u q u)^2/(2*(1-δ))≤R^2/(2*(1-δ)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (fisher_nonneg _ _ _) hR 2) (by linarith)
    by_cases h:ω∈E
    · rw [Set.indicator_of_mem h]
      have hbound:prob (p ω) w≤c := by
        apply (div_le_iff₀ hpos).1 at hL
        have hm': Real.exp ((Fintype.card K:ℝ)*((fisher u q u)^2/(2*(1-δ))
          -(fisher u q (p ω))^2/(4*B^2))) ≤ k := by
          unfold k kineticEnvelope
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hz:0≤(fisher u q (p ω))^2/(4*B^2):=by positivity
          linarith
        exact hL.trans ((mul_le_mul_of_nonneg_right hm' hpos.le).trans_eq (by unfold c; ring))
      exact hbound.trans (by nlinarith [mul_nonneg hc he])
    · rw [Set.indicator_of_notMem h,zero_add]
      have ht:=fisher_triangle u (p ω) q u
      rw [fisher_symm u (p ω) q] at ht
      have hdist:A-R≤fisher u q (p ω):=by
        have hh : A≤fisher u (p ω) u := not_lt.mp h
        linarith
      have hsq:(A-R)^2≤(fisher u q (p ω))^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hAR) hdist 2
      have hbound:Real.exp ((Fintype.card K:ℝ)*((fisher u q u)^2/(2*(1-δ))
        -(fisher u q (p ω))^2/(4*B^2)))≤k*e := by
        unfold k e kineticEnvelope separationEnvelope
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hl:=div_le_div_of_nonneg_right hsq (by positivity : (0:ℝ)≤4*B^2)
        calc
          _≤(Fintype.card K:ℝ)*(R^2/(2*(1-δ))-(A-R)^2/(4*B^2)) :=
            mul_le_mul_of_nonneg_left (sub_le_sub hbase hl) (by positivity)
          _=_:=by ring
      apply (div_le_iff₀ hpos).1 at hL
      exact hL.trans ((mul_le_mul_of_nonneg_right hbound hpos.le).trans_eq (by unfold c; ring))
  have hi:Integrable (E.indicator (fun _=>(1:ℝ))) ν:=(integrable_const 1).indicator hE
  have hj:Integrable (fun ω=>c*(E.indicator (fun _=>(1:ℝ)) ω+e)) ν:=
    (hi.add (integrable_const e)).const_mul c
  unfold mixture priorMass
  calc
    _≤∫ ω,c*(E.indicator (fun _=>(1:ℝ)) ω+e) ∂ν :=
      integral_mono (integrable_prob ν p hm hn hs w) hj hpoint
    _=_ :=by
      rw [integral_const_mul,integral_add hi (integrable_const e),integral_indicator_const 1 hE]
      simp [c,k,e,E]

#print axioms fisher_controls_relative
#print axioms fisher_ball_all_positive
#print axioms mixture_likelihood_bound
end FractalOverlap
