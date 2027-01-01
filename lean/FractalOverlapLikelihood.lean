import FractalOverlapAnnuli
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Finite probability likelihood bounds using the exact local quadratic
coefficient and Hellinger separation, including priors on the boundary of
the simplex. -/
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalOverlap
open FractalEmpirical FractalTest FractalMixture
variable {V K Ω:Type*} [Fintype V] [DecidableEq V] [Fintype K] [MeasurableSpace Ω]

def kl (q p:V→ℝ) := ∑ v,q v*Real.log (q v/p v)
def logError (δ t:ℝ) := t-1+(t-1)^2/(2*(1-δ))-t*Real.log t

lemma logError_deriv (δ t:ℝ) (ht:0<t) (hd:δ<1) :
    HasDerivAt (logError δ) ((t-1)/(1-δ)-Real.log t) t := by
  unfold logError
  have h1:HasDerivAt (fun t:ℝ=>t-1) 1 t:=by simpa using (hasDerivAt_id t).sub_const (1:ℝ)
  have h2:HasDerivAt (fun t:ℝ=>(t-1)^2/(2*(1-δ))) (2*(t-1)/(2*(1-δ))) t:=by
    simpa using (h1.pow 2).div_const (2*(1-δ))
  have h3:HasDerivAt (fun t:ℝ=>t*Real.log t) (Real.log t+t*t⁻¹) t:=by
    change HasDerivAt ((id:ℝ→ℝ)*Real.log) _ t
    simpa using (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
  convert (h1.add h2).sub h3 using 1
  have hh:1-δ≠0:=by linarith
  field_simp
  ring

lemma log_local_quadratic (δ t:ℝ) (hd:0≤δ) (hd':δ<1)
    (ht:1-δ≤t) (ht':t≤1+δ) :
    t*Real.log t≤t-1+(t-1)^2/(2*(1-δ)) := by
  let f:=logError δ
  have hp:0<1-δ:=by linarith
  have hc : ContinuousOn f (Icc (1-δ) (1+δ)) :=
    fun x hx=>(logError_deriv δ x (hp.trans_le hx.1) hd').continuousAt.continuousWithinAt
  have hzero:f 1=0:=by simp [f,logError]
  have h1:0≤f t:=by
    by_cases h:1≤t
    · have hm:MonotoneOn f (Icc 1 (1+δ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · apply hc.mono; intro x hx; exact ⟨by linarith [hx.1],hx.2⟩
        · intro x hx
          rw [interior_Icc] at hx
          exact (logError_deriv δ x (by linarith [hx.1]) hd').differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hh:=logError_deriv δ x (by linarith [hx.1]) hd'
          change 0≤deriv (logError δ) x
          rw [hh.deriv]
          have hl:=Real.log_le_sub_one_of_pos (show 0<x by linarith [hx.1])
          have hg:x-1≤(x-1)/(1-δ):=(le_div_iff₀ hp).2 (by nlinarith [mul_nonneg hd (sub_nonneg.mpr hx.1.le)])
          linarith
      rw [←hzero]
      exact hm ⟨le_rfl,by linarith⟩ ⟨h,ht'⟩ h
    · have hm:AntitoneOn f (Icc (1-δ) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · apply hc.mono; intro x hx; exact ⟨hx.1,by linarith [hx.2]⟩
        · intro x hx
          rw [interior_Icc] at hx
          exact (logError_deriv δ x (hp.trans hx.1) hd').differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hh:=logError_deriv δ x (hp.trans hx.1) hd'
          change deriv (logError δ) x≤0
          rw [hh.deriv]
          have hl:=Real.log_le_sub_one_of_pos (inv_pos.mpr (hp.trans hx.1))
          rw [Real.log_inv] at hl
          have hg:(x-1)/(1-δ)≤(x-1)/x:=by
            apply (div_le_div_iff₀ hp (hp.trans hx.1)).2
            nlinarith [mul_nonpos_of_nonpos_of_nonneg (show x-1≤0 by linarith [hx.2]) (show 0≤x-(1-δ) by linarith [hx.1])]
          have hq:(x-1)/x=1-x⁻¹:=by field_simp [ne_of_gt (hp.trans hx.1)]
          linarith
      rw [←hzero]
      exact hm ⟨ht,le_of_not_ge h⟩ ⟨by linarith,le_rfl⟩ (le_of_not_ge h)
  exact sub_nonneg.mp h1

/-- Sharp upper quadratic KL estimate whenever q/u stays within δ of one. -/
lemma kl_local_upper (u q:V→ℝ) (hu:∀ v,0<u v)
    (hs:∑ v,q v=∑ v,u v) (δ:ℝ) (hd:0≤δ) (hd':δ<1)
    (hr:∀ v,|q v/u v-1|≤δ) :
    kl q u≤(fisher u q u)^2/(2*(1-δ)) := by
  have h (v:V):q v*Real.log (q v/u v)≤q v-u v+((q v-u v)/Real.sqrt (u v))^2/(2*(1-δ)) := by
    have ht:=abs_le.mp (hr v)
    have hh:=log_local_quadratic δ (q v/u v) hd hd' (by linarith) (by linarith)
    have hmul:=mul_le_mul_of_nonneg_left hh (hu v).le
    have ht':u v≠0:=(hu v).ne'
    have hs':Real.sqrt (u v)≠0:=ne_of_gt (Real.sqrt_pos.2 (hu v))
    have he : u v*(q v/u v*Real.log (q v/u v))=q v*Real.log (q v/u v):=by field_simp
    have he' : u v*(q v/u v-1+(q v/u v-1)^2/(2*(1-δ))) =
        q v-u v+((q v-u v)/Real.sqrt (u v))^2/(2*(1-δ)) := by
      rw [div_pow,Real.sq_sqrt (hu v).le]
      have hδ : 1-δ≠0:=by linarith
      field_simp
    rwa [he,he'] at hmul
  unfold kl
  calc
    _≤∑ v, (q v-u v+((q v-u v)/Real.sqrt (u v))^2/(2*(1-δ))) :=
      sum_le_sum fun v _=>h v
    _=_ := by
      rw [sum_add_distrib,sum_sub_distrib,hs,sub_self,zero_add,←sum_div]
      change euSq (delta u q u)/(2*(1-δ))=_
      rw [←euNorm_sq]
      rfl

lemma kl_hellinger (p q:V→ℝ) (hp:∀ v,0<p v) (hq:∀ v,0<q v)
    (hs:∑ v,p v=∑ v,q v) :
    ∑ v,(Real.sqrt (q v)-Real.sqrt (p v))^2 ≤ kl q p := by
  have h (v:V):
      q v*Real.log (q v/p v) ≥ 2*q v-2*Real.sqrt (q v)*Real.sqrt (p v) := by
    have hp':0<Real.sqrt (p v):=Real.sqrt_pos.2 (hp v)
    have hq':0<Real.sqrt (q v):=Real.sqrt_pos.2 (hq v)
    have hh:=Real.log_le_sub_one_of_pos (div_pos hp' hq')
    rw [Real.log_div hp'.ne' hq'.ne',Real.log_sqrt (hp v).le,Real.log_sqrt (hq v).le] at hh
    have hlog:=Real.log_div (hq v).ne' (hp v).ne'
    have hsq:=Real.sq_sqrt (hq v).le
    have hm:=mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ)≤2) (hq v).le)
    have he:2*q v*(Real.sqrt (p v)/Real.sqrt (q v)-1) =
        2*Real.sqrt (q v)*Real.sqrt (p v)-2*q v := by
      have hdv:q v/Real.sqrt (q v)=Real.sqrt (q v) :=
        (div_eq_iff hq'.ne').2 (by nlinarith [hsq])
      calc
        _=2*(q v/Real.sqrt (q v))*Real.sqrt (p v)-2*q v:=by ring
        _=_:=by rw [hdv]
    rw [he] at hm
    rw [hlog]
    nlinarith
  unfold kl
  refine le_trans ?_ (sum_le_sum fun v _=>h v)
  have he (v:V):(Real.sqrt (q v)-Real.sqrt (p v))^2 =
      q v+p v-2*Real.sqrt (q v)*Real.sqrt (p v) := by
    nlinarith [Real.sq_sqrt (hq v).le,Real.sq_sqrt (hp v).le]
  simp_rw [he,sum_sub_distrib,sum_add_distrib,←mul_sum,hs]
  ring_nf
  exact le_rfl

/-- The Hellinger quadratic lower bound in the same Fisher metric. -/
lemma fisher_kl_lower (u p q:V→ℝ) (hu:∀ v,0<u v)
    (hp:∀ v,0<p v) (hq:∀ v,0<q v) (hps:∑ v,p v=1) (hqs:∑ v,q v=1)
    (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B) :
    (fisher u q p)^2 ≤ 4*B^2*kl q p := by
  have he (v:V):((q v-p v)/Real.sqrt (u v))^2 ≤ 4*B^2*(Real.sqrt (q v)-Real.sqrt (p v))^2 := by
    have h1:Real.sqrt (q v)≤1:=by
      apply (Real.sqrt_le_sqrt (p_le_one q (fun a=>(hq a).le) hqs v)).trans_eq; norm_num
    have h2:Real.sqrt (p v)≤1:=by
      apply (Real.sqrt_le_sqrt (p_le_one p (fun a=>(hp a).le) hps v)).trans_eq; norm_num
    have h3:(Real.sqrt (q v)+Real.sqrt (p v))^2≤4:=by
      nlinarith [Real.sqrt_nonneg (q v),Real.sqrt_nonneg (p v)]
    have hq':q v-p v=(Real.sqrt (q v)-Real.sqrt (p v))*(Real.sqrt (q v)+Real.sqrt (p v)):=by
      nlinarith [Real.sq_sqrt (hq v).le,Real.sq_sqrt (hp v).le]
    have h4:(1/Real.sqrt (u v))^2≤B^2:=pow_le_pow_left₀ (by positivity) (hb v) 2
    have ht: ((q v-p v)/Real.sqrt (u v))^2 =
        (Real.sqrt (q v)-Real.sqrt (p v))^2 *
          ((Real.sqrt (q v)+Real.sqrt (p v))^2*(1/Real.sqrt (u v))^2) := by rw [hq']; ring
    rw [ht]
    have hh:=mul_le_mul h3 h4 (sq_nonneg _) (by norm_num : (0:ℝ)≤4)
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)
  unfold fisher
  rw [euNorm_sq]
  unfold euSq delta
  refine (sum_le_sum fun v _=>he v).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left (kl_hellinger p q hp hq (hps.trans hqs.symm))
  positivity

lemma log_product_empirical (p:V→ℝ) (hp:∀ v,0<p v) (w:K→V) (hk:Fintype.card K≠0) :
    Real.log (prob p w)=(Fintype.card K:ℝ)*∑ v,empirical v w*Real.log (p v) := by
  unfold prob
  rw [Real.log_prod (fun i _=>(hp (w i)).ne'),empirical_expect w (fun v=>Real.log (p v)) hk]
  unfold sampleSum
  have h:(Fintype.card K:ℝ)≠0:=by exact_mod_cast hk
  field_simp

lemma log_likelihood (u p:V→ℝ) (hu:∀ v,0<u v) (hp:∀ v,0<p v)
    (w:K→V) (hk:Fintype.card K≠0) (hq:∀ v,0<empirical v w) :
    Real.log (prob p w/prob u w)=(Fintype.card K:ℝ)*
      (kl (fun v=>empirical v w) u-kl (fun v=>empirical v w) p) := by
  have hpp : prob p w≠0:=ne_of_gt (prod_pos fun i _=>hp (w i))
  have huu : prob u w≠0:=ne_of_gt (prod_pos fun i _=>hu (w i))
  rw [Real.log_div hpp huu,log_product_empirical p hp w hk,log_product_empirical u hu w hk]
  unfold kl
  simp_rw [Real.log_div (ne_of_gt (hq _)) (ne_of_gt (hu _)), Real.log_div (ne_of_gt (hq _)) (ne_of_gt (hp _)),
    mul_sub,sum_sub_distrib]
  ring

lemma prob_zero_of_missing (p:V→ℝ) (w:K→V) (hq:∀ v,0<empirical v w)
    (v:V) (hp:p v=0) : prob p w=0 := by
  have he:∃ i,w i=v := by
    by_contra! h
    have h0:empirical v w=0:=by
      unfold empirical
      simp [FractalEmpirical.indicator,h]
    linarith [hq v]
  obtain ⟨i,hi⟩:=he
  unfold prob
  exact prod_eq_zero (mem_univ i) (hi ▸ hp)

theorem likelihood_upper (u p:V→ℝ) (hu:∀ v,0<u v) (hp:∀ v,0≤p v)
    (hs:∑ v,u v=1) (hps:∑ v,p v=1) (w:K→V) (hk:Fintype.card K≠0)
    (hq:∀ v,0<empirical v w)
    (δ:ℝ) (hd:0≤δ) (hd':δ<1) (hr:∀ v,|empirical v w/u v-1|≤δ)
    (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B) :
    prob p w/prob u w ≤ Real.exp ((Fintype.card K:ℝ)*
      ((fisher u (fun v=>empirical v w) u)^2/(2*(1-δ))
        -(fisher u (fun v=>empirical v w) p)^2/(4*B^2))) := by
  by_cases hp':∀ v,0<p v
  · have hpos:0<prob p w/prob u w:=div_pos (prod_pos fun i _=>hp' (w i)) (prod_pos fun i _=>hu (w i))
    rw [←Real.exp_log hpos,Real.exp_le_exp,log_likelihood u p hu hp' w hk hq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hl:=kl_local_upper u (fun v=>empirical v w) hu ((empirical_sum w hk).trans hs.symm) δ hd hd' hr
    have hh:=fisher_kl_lower u p (fun v=>empirical v w) hu hp' hq hps (empirical_sum w hk) B hB hb
    have hl' := (div_le_iff₀ (show 0<4*B^2 by positivity)).2 (by linarith : (fisher u (fun v=>empirical v w) p)^2 ≤ kl (fun v=>empirical v w) p*(4*B^2))
    linarith
  · push_neg at hp'
    obtain ⟨v,hv⟩:=hp'
    rw [prob_zero_of_missing p w hq v (le_antisymm hv (hp v)),zero_div]
    exact (Real.exp_pos _).le

#print axioms log_local_quadratic
#print axioms kl_local_upper
#print axioms kl_hellinger
#print axioms fisher_kl_lower
#print axioms log_likelihood
#print axioms likelihood_upper
end FractalOverlap
