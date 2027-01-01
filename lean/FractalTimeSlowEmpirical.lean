import FractalTimeHybridEntropyRate

/-! The slow component concentrates in empirical frequency at the
initial-letter vertex of the simplex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalHaar
variable {V:Type*} [Fintype V] [DecidableEq V]

def initialFrequency (x:V) (v:V):ℝ := FractalEmpirical.indicator v x

lemma initialFrequency_box (x:V) : initialFrequency x∈box := by
  constructor <;> intro v <;> unfold initialFrequency FractalEmpirical.indicator <;> split <;> norm_num

lemma empirical_dist_initial {n:ℕ} (w:Fin n→V) (x:V) (hn:0<n):
    dist (fun v=>empirical v w) (initialFrequency x)≤mismatch (fun _=>x) w/(n:ℝ) := by
  have hN:0<(n:ℝ):=by positivity
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (div_nonneg (mismatch_nonneg _ _) hN.le)]
  intro v
  change |empirical v w-initialFrequency x v|≤_
  unfold initialFrequency FractalEmpirical.indicator empirical mismatch
  rw [Fintype.card_fin]
  have hsum (i:Fin n): (if w i=v then (1:ℝ) else 0)-
      (if x=v then 1 else 0)≤(if w i=x then 0 else 1) := by
    by_cases h1:w i=v <;> by_cases h2:x=v <;> by_cases h3:w i=x <;> simp_all
  have hsum' (i:Fin n): -(if w i=x then (0:ℝ) else 1)≤
      (if w i=v then 1 else 0)-(if x=v then 1 else 0) := by
    by_cases h1:w i=v <;> by_cases h2:x=v <;> by_cases h3:w i=x <;> simp_all
  have h1:=sum_le_sum fun i (_:i∈(Finset.univ:Finset (Fin n)))=>hsum i
  have h2:=sum_le_sum fun i (_:i∈(Finset.univ:Finset (Fin n)))=>hsum' i
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1 h2
  rw [sum_neg_distrib] at h2
  change |(∑ i:Fin n,if w i=v then (1:ℝ) else 0)/(n:ℝ)-(if x=v then 1 else 0)|≤
      (∑ i:Fin n,if w i=x then (0:ℝ) else 1)/(n:ℝ)
  rw [show (∑ i:Fin n,if w i=v then (1:ℝ) else 0)/(n:ℝ)-(if x=v then 1 else 0)=
    ((∑ i:Fin n,if w i=v then (1:ℝ) else 0)-(n:ℝ)*(if x=v then 1 else 0))/(n:ℝ) by field_simp,
    abs_div,abs_of_pos hN]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨h2,h1⟩) hN.le

lemma slowWord_mass_le (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1) (c:ℕ→ℝ) (s:ℝ) (n:ℕ):
    ∑ y:Fin n→V,slowWord U x E c s n y≤1 := by
  unfold slowWord
  have hh:=coherentWord_mass U hU x (criticalCut (fun i=>Complex.normSq (U x i)) E c s n)
  have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ =
    (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  rw [hf] at hh
  rw [hh]
  calc
    _≤∑ w:Fin n→V,prob (fun i=>Complex.normSq (U x i)) w:=sum_le_sum fun w _=>by
      split <;> simp [prob_nonneg _ (fun i=>Complex.normSq_nonneg (U x i)) w]
    _=1:=by
      unfold prob
      rw [←Fintype.prod_sum (fun (_:Fin n) (i:V)=>Complex.normSq (U x i))]
      simp [hu]

lemma slowWord_mass_limit (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|)) (hE:∀ i,E i≠0)
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ):
    Tendsto (fun n=>∑ y:Fin n→V,slowWord U x E c s n y) atTop
      (𝓝 ((gaussianReal 0 1 (Iic (-s))).toReal)) := by
  have hh:=critical_slow_mass (fun i=>Complex.normSq (U x i)) E (fun i=>Complex.normSq_nonneg _) hu hv (fun i _=>hE i) c hc s
  apply hh.congr
  intro n
  unfold slowWord
  have h:=coherentWord_mass U hU x (criticalCut (fun i=>Complex.normSq (U x i)) E c s n)
  have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ =
    (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  rw [hf] at h
  exact h.symm

lemma slowWord_hamming_limit (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|)) (hE:∀ i,E i≠0)
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ):
    Tendsto (fun n=>∑ y:Fin n→V,slowWord U x E c s n y * (mismatch (fun _=>x) y/(n:ℝ)))
      atTop (𝓝 0) := by
  let q:=slowWord U x E c s
  let δ:=criticalRadius U x E c s
  have hq:∀ n y,0≤q n y:=fun n y=>Complex.normSq_nonneg _
  have hqs (n:ℕ):∑ y,q n y≤1:=slowWord_mass_le U hU x E hu c s n
  have hδ(n:ℕ):0≤δ n:=by unfold δ criticalRadius radiusFrac; positivity
  have hh:=critical_hamming U hU x E c s hu hv hc (fun i _=>hE i)
  have ht:=hh.1.add hh.2
  simp only [add_zero] at ht
  apply squeeze_zero' _ _ ht
  · exact Eventually.of_forall fun n=>sum_nonneg fun y _=>mul_nonneg (hq n y) (div_nonneg (mismatch_nonneg _ _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp_rw [←mul_div_assoc]
    rw [←sum_div]
    exact hamming_expected_fraction_bound n hn (fun _=>x) (q n) (hq n) (hqs n) (δ n) (hδ n)

theorem slow_empirical_continuous_test (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|)) (hE:∀ i,E i≠0)
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ) (F:(V→ℝ)→ℝ) (hF:Continuous F):
    Tendsto (empiricalTest (slowWord U x E c s) F) atTop
      (𝓝 ((gaussianReal 0 1 (Iic (-s))).toReal*F (initialFrequency x))) := by
  let q:=slowWord U x E c s
  let b:=F (initialFrequency x)
  have hM0 : (box (V:=V)).Nonempty := ⟨initialFrequency x,initialFrequency_box x⟩
  have hcompact:IsCompact (box (V:=V)):=isCompact_Icc
  obtain ⟨u,hu',hmax⟩:=hcompact.exists_isMaxOn hM0 (hF.abs.continuousOn)
  let M:=|F u|+1
  have hMp:0<M:=by dsimp [M]; positivity
  have hbound(p:V→ℝ)(hp:p∈box):|F p|≤M:=(hmax hp).trans (by dsimp [M]; linarith)
  have huni:=hcompact.uniformContinuousOn_of_continuous hF.continuousOn
  have hm:=slowWord_mass_limit U hU x E hu hv hE c hc s
  have htarget:=hm.mul_const b
  have herr : Tendsto (fun n:ℕ=> dist ((∑ w:Fin n→V,q n w)*b) (empiricalTest q F n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hclose⟩:=Metric.uniformContinuousOn_iff.mp huni (ε/2) (by positivity)
    let C:=2*M/δ
    have hC:0<C:=by dsimp [C]; positivity
    have hham:= (slowWord_hamming_limit U hU x E hu hv hE c hc s).const_mul C
    simp only [mul_zero] at hham
    filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp hham (ε/2) (by positivity)] with n hn hhn
    rw [dist_eq_norm,Real.norm_eq_abs,sub_zero] at hhn
    have hpoint(w:Fin n→V):|F (fun v=>empirical v w)-b|≤ε/2+C*(mismatch (fun _=>x) w/(n:ℝ)) := by
      by_cases h:mismatch (fun _=>x) w/(n:ℝ)<δ
      · have hh:=hclose _ (empirical_box w) _ (initialFrequency_box x)
          ((empirical_dist_initial w x hn).trans_lt h)
        rw [Real.dist_eq] at hh
        have hp:0≤C*(mismatch (fun _=>x) w/(n:ℝ)):=mul_nonneg hC.le (div_nonneg (mismatch_nonneg _ _) (Nat.cast_nonneg _))
        exact hh.le.trans (le_add_of_nonneg_right hp)
      · have h1:=hbound _ (empirical_box w)
        have h2:=hbound _ (initialFrequency_box x)
        have hh : |F (fun v=>empirical v w)-b|≤2*M := by
          dsimp [b]
          have ht:=abs_sub_le (F (fun v=>empirical v w)) 0 (F (initialFrequency x))
          simp at ht
          linarith
        have hCmul:=mul_le_mul_of_nonneg_left (le_of_not_gt h) hC.le
        have hCd:C*δ=2*M:=by dsimp [C]; field_simp
        rw [hCd] at hCmul
        linarith
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,Real.dist_eq,abs_sub_comm,empiricalTest,sum_mul,←sum_sub_distrib]
    simp_rw [←mul_sub]
    calc
      _ ≤ ∑ w:Fin n→V,|q n w*(F (fun v=>empirical v w)-b)|:=abs_sum_le_sum_abs _ _
      _ ≤ ∑ w:Fin n→V,q n w*(ε/2+C*(mismatch (fun _=>x) w/(n:ℝ))) := by
        apply sum_le_sum
        intro w _
        rw [abs_mul,abs_of_nonneg (show 0≤q n w from Complex.normSq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hpoint w) (Complex.normSq_nonneg _)
      _ < ε := by
        simp_rw [mul_add,sum_add_distrib,←sum_mul,show ∀ a b:ℝ,a*(C*b)=C*(a*b) from fun a b=>by ring,←mul_sum]
        have hmass:=slowWord_mass_le U hU x E hu c s n
        have h1:=mul_le_mul_of_nonneg_right hmass (show 0≤ε/2 by positivity)
        have h2:= (le_abs_self _).trans_lt hhn
        dsimp [q] at h1 ⊢
        linarith

  exact htarget.congr_dist herr

#print axioms empirical_dist_initial
#print axioms slow_empirical_continuous_test
end FractalTimeGrouping
