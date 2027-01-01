import FractalTimeTypeCount

/-! Uniform finite type-class Stirling estimate and entropy approximation
for an arbitrary exchangeable subprobability. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter Real
open scoped BigOperators Topology
namespace FractalTimeGrouping
open FractalEmpirical FractalTypes FractalEntropyFinite
variable {V:Type*} [Fintype V] [DecidableEq V]

lemma histogram_total {n:ℕ} (w:Fin n→V):
    ∑ v,(histogram w v).val=n := by
  unfold histogram
  exact (card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=w) (fun _ _=>mem_univ _)).symm.trans (by simp)

lemma empirical_histogram {n:ℕ} (w:Fin n→V) (v:V):
    empirical v w=((histogram w v).val:ℝ)/n := by
  unfold empirical histogram indicator
  rw [sum_boole]
  simp only [Fintype.card_fin]

lemma empirical_entropy_log {n:ℕ} (w:Fin n→V) (hn:0<n):
    (n:ℝ)*entropy (fun v=>empirical v w)=
      (n:ℝ)*log n-∑ v,((histogram w v).val:ℝ)*log (histogram w v).val := by
  let k : V→ℕ:=fun v=>(histogram w v).val
  have hk:∑ v,(k v:ℝ)=n:=by exact_mod_cast histogram_total w
  have hN:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  unfold entropy
  rw [mul_sum]
  simp_rw [empirical_histogram,Real.negMulLog_def]
  have he (v:V) : (n:ℝ)*(-((k v:ℝ)/n)*log ((k v:ℝ)/n))=
      (k v:ℝ)*log n-(k v:ℝ)*log (k v) := by
    by_cases h:k v=0
    · simp [h]
    · rw [Real.log_div (by exact_mod_cast h) hN]
      field_simp <;> ring
  change ∑ v,(n:ℝ)*(-((k v:ℝ)/n)*log ((k v:ℝ)/n))=_
  simp_rw [he]
  rw [sum_sub_distrib,←sum_mul,hk]

lemma type_size_pos {n:ℕ} (w:Fin n→V):0<typeSize (histogram w) := by
  unfold typeSize
  exact Finset.card_pos.mpr ⟨w,by simp⟩

lemma type_log_formula {n:ℕ} (w:Fin n→V):
    log (typeSize (histogram w):ℝ)=log (n.factorial:ℝ) -
      ∑ v,log ((histogram w v).val.factorial:ℝ) := by
  have h:=congrArg (fun x:ℕ=>(x:ℝ)) (type_card_factorial w)
  push_cast at h
  have hpos: 0<(typeSize (histogram w):ℝ):=by exact_mod_cast type_size_pos w
  have hf (v:V):0<((histogram w v).val.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
  have hp:0<∏ v,((histogram w v).val.factorial:ℝ):=prod_pos (fun v _=>hf v)
  have hh:=congrArg log h
  rw [Real.log_mul hpos.ne' hp.ne',Real.log_prod (fun v _=>(hf v).ne')] at hh
  linarith

def typeError (V:Type*) [Fintype V] (n:ℕ):ℝ :=
  ((Fintype.card V:ℝ)+1)*(log ((n:ℝ)+1)+1)

lemma type_entropy_uniform_error {n:ℕ} (w:Fin n→V) (hn:0<n):
    |log (typeSize (histogram w):ℝ)-(n:ℝ)*entropy (fun v=>empirical v w)|≤typeError V n := by
  let k:V→ℕ:=fun v=>(histogram w v).val
  let r : ℕ→ℝ:=fun j=>log (j.factorial:ℝ)-((j:ℝ)*log j-j)
  have hk:∑ v,(k v:ℝ)=n:=by exact_mod_cast histogram_total w
  have he: log (typeSize (histogram w):ℝ)-(n:ℝ)*entropy (fun v=>empirical v w)=r n-∑ v,r (k v) := by
    rw [type_log_formula,empirical_entropy_log w hn]
    unfold r
    simp_rw [sum_sub_distrib]
    change _ = _
    rw [hk]
    ring
  rw [he]
  have hb (v:V):|r (k v)|≤log ((n:ℝ)+1)+1 := by
    apply (factorial_log_error (k v)).trans
    have h : (k v:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ (histogram w v).isLt
    have hp : 0<(k v:ℝ)+1:=by positivity
    have hh:=Real.log_le_log hp (show (k v:ℝ)+1≤(n:ℝ)+1 by linarith)
    push_cast
    linarith only [hh]
  apply le_trans (show |r n-∑ v,r (k v)|≤|r n|+|∑ v,r (k v)| by simpa using abs_sub_le (r n) 0 (∑ v,r (k v)))
  apply le_trans (add_le_add (factorial_log_error n) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _=>hb v)))
  unfold typeError
  simp [mul_add]
  ring_nf
  rfl

lemma type_subprob_entropy_le {n:ℕ} (q:(Fin n→V)→ℝ) (hq:∀ w,0≤q w)
    (hq1:∑ w,q w≤1) :
    0≤entropy (typeMass q) ∧ entropy (typeMass q)≤1+(Fintype.card V:ℝ)*log (n+1) := by
  let p:=typeMass q
  have hp : ∀ t,0≤p t:=typeMass_nonneg q hq
  have hp1 : ∑ t,p t≤1:=(typeMass_sum q).le.trans hq1
  have hp0:0≤∑ t,p t:=sum_nonneg (fun t _=>hp t)
  have hw : ∀ t,p t≤1:=fun t=>(single_le_sum (fun t _=>hp t) (mem_univ t)).trans hp1
  refine ⟨entropy_nonneg p hp hw,?_⟩
  apply (entropy_subprob_bound p hp).trans
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin,prod_const,card_univ,Nat.cast_pow,Real.log_pow]
  push_cast
  have hnlog:0≤log ((n:ℝ)+1):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hneg:=Real.negMulLog_le_one_sub_self hp0
  have hmul:=mul_le_mul_of_nonneg_right hp1 (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) hnlog)
  linarith

theorem exchangeable_entropy_error {n:ℕ} (q:(Fin n→V)→ℝ)
    (hq:∀ w,0≤q w) (hq1:∑ w,q w≤1)
    (hperm:∀ (e:Equiv.Perm (Fin n)) w,q (w∘e)=q w) (hn:0<n):
    |entropy q-(n:ℝ)*∑ w,q w*entropy (fun v=>empirical v w)|≤
      1+(Fintype.card V:ℝ)*log (n+1)+typeError V n := by
  have hh (w z:Fin n→V) (hz:histogram w=histogram z):q w=q z := by
    obtain ⟨e,he⟩:=histogram_exists_perm z w hz
    rw [←he,hperm]
  rw [entropy_type_split q hh]
  have hterm : (∑ t:V→Fin (n+1),typeMass q t*log (typeSize t:ℝ))=
      ∑ w,q w*log (typeSize (histogram w):ℝ) := by
    unfold typeMass
    simp_rw [sum_mul]
    rw [←sum_fiberwise univ histogram (fun w=>q w*log (typeSize (histogram w):ℝ))]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro w hw
    rw [(mem_filter.mp hw).2]
  rw [hterm,mul_sum]
  have hrewrite:
      (∑ w:Fin n→V,(q w*log (typeSize (histogram w):ℝ)-
        (n:ℝ)*(q w*entropy (fun v=>empirical v w)))) =
      ∑ w:Fin n→V,q w*(log (typeSize (histogram w):ℝ)-(n:ℝ)*entropy (fun v=>empirical v w)) := by
    exact sum_congr rfl (fun _ _=>by ring)
  have hte:=type_subprob_entropy_le q hq hq1
  have htri : |entropy (typeMass q)+(∑ w,q w*log (typeSize (histogram w):ℝ))-
        ∑ w:Fin n→V,(n:ℝ)*(q w*entropy (fun v=>empirical v w))| ≤
      entropy (typeMass q)+
        |∑ w:Fin n→V,q w*(log (typeSize (histogram w):ℝ)-(n:ℝ)*entropy (fun v=>empirical v w))| := by
    rw [←hrewrite,sum_sub_distrib]
    let hsumA : ℝ := ∑ w:Fin n→V,q w*log (typeSize (histogram w):ℝ)
    let hsumB : ℝ := ∑ w:Fin n→V,(n:ℝ)*(q w*entropy (fun v=>empirical v w))
    have hi : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ =
      (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
    have hi' := congrArg (@Finset.univ (Fin n→V)) hi
    try rw [hi']
    change |entropy (typeMass q)+hsumA-hsumB|≤ entropy (typeMass q)+|hsumA-hsumB|
    rw [show entropy (typeMass q)+hsumA-hsumB=entropy (typeMass q)+(hsumA-hsumB) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hte.1])

  apply htri.trans
  apply add_le_add hte.2
  apply (abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul,abs_of_nonneg (hq _)]
  apply (sum_le_sum fun w _=>mul_le_mul_of_nonneg_left (type_entropy_uniform_error w hn) (hq w)).trans
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right hq1 ?_).trans_eq (one_mul _)
  unfold typeError
  have hlog:0≤log ((n:ℝ)+1):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  positivity

#print axioms type_entropy_uniform_error
#print axioms exchangeable_entropy_error
end FractalTimeGrouping
