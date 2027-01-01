import FractalTimeActualEntropyEndpoint

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset Classical Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalHaar
variable {V:Type*} [Fintype V] [DecidableEq V]

def prefixReadout (Q:(n:ℕ)→(Fin n→V)→ℝ) (m:ℕ) (a:Fin m→V) (n:ℕ):ℝ :=
  marginalEvent (Q (m+n)) a (fun i=>finSumFinEquiv (Sum.inl i))

lemma prefixReadout_split (Q:(n:ℕ)→(Fin n→V)→ℝ) (m:ℕ) (a:Fin m→V) (n:ℕ):
    prefixReadout Q m a n=∑ y:Fin n→V,Q (m+n) (splitWordEquiv finSumFinEquiv (a,y)) :=
  marginalEvent_split _ _

lemma hybrid_perm (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ)
    (e:Equiv.Perm (Fin n)) (y:Fin n→V) :
    hybridPosition U x E c s n (y∘e)=hybridPosition U x E c s n y := by
  rw [hybrid_word_eq,hybrid_word_eq,fastWord_perm]
  unfold slowWord
  rw [coherentWord_perm U x _ y e]
  intro v
  unfold criticalCut
  simp only [Function.comp_apply, Equiv.prod_comp e (fun i=>E (v i))]

lemma prefixReadout_l1 (P Q:(n:ℕ)→(Fin n→V)→ℝ) (m:ℕ) (a:Fin m→V) (n:ℕ):
    |prefixReadout P m a n-prefixReadout Q m a n|≤ ∑ y:Fin (m+n)→V,|P (m+n) y-Q (m+n) y| := by
  unfold prefixReadout marginalEvent
  rw [←sum_sub_distrib]
  simp_rw [←sub_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  split <;> simp [abs_nonneg]

theorem hybrid_prefix_limit (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|)) (hE:∀ i,E i≠0)
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ) (m:ℕ) (a:Fin m→V):
    Tendsto (prefixReadout (hybridPosition U x E c s) m a) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal*prob (initialFrequency x) a+
        (1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*dephasedPosition U x E m a)) := by
  let Q:=hybridPosition U x E c s
  let F:(V→ℝ)→ℝ:=fun p=>prob p a
  have hF:Continuous F:=by
    unfold F prob
    exact continuous_finsetProd _ fun i _=>continuous_apply (a i)
  have hh:=hybrid_empirical_weak_limit U hU x E hu hv hE c hc s F hF
  have hsh:Tendsto (fun n:ℕ=>m+n) atTop atTop:=by simpa [Nat.add_comm] using tendsto_add_atTop_nat m
  have hlim:=hh.comp hsh
  change Tendsto (fun n=>empiricalTest Q F (m+n)) atTop _ at hlim
  have herr:Tendsto (fun n=>dist (empiricalTest Q F (m+n)) (prefixReadout Q m a n)) atTop (𝓝 0):=by
    have hdiv:Tendsto (fun n:ℕ=>(m:ℝ)^2/((m+n:ℕ):ℝ)) atTop (𝓝 0):=by
      have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hsh
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h).const_mul ((m:ℝ)^2)
    apply squeeze_zero' (Eventually.of_forall fun n=>dist_nonneg) _ hdiv
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.dist_eq]
    have hmass : (∑ y:Fin (m+n)→V,Q (m+n) y)≤1:=by
      simp_rw [Q,hybrid_word_eq]
      exact hybrid_mass_le U hU x E c s hu _ (by omega)
    have hnon : ∀ y:Fin (m+n)→V,0≤Q (m+n) y:=by
      intro y
      change 0≤hybridPosition U x E c s (m+n) y
      rw [hybrid_word_eq]
      exact add_nonneg (Complex.normSq_nonneg _) (fastWord_nonneg U x E c s _ _)
    have h := empirical_moment_prefix_error (J:=Fin m) (K:=Fin (m+n))
      (by simp; omega) (Q (m+n)) hnon hmass (hybrid_perm U x E c s _) a
      (fun i=>finSumFinEquiv (Sum.inl i))
      (fun _ _ he=>Sum.inl.inj (finSumFinEquiv.injective he))
    simpa [empiricalTest,F,prefixReadout] using h
  have ht:=hlim.congr_dist herr
  simpa only [Q,F,←actual_time_prior U x E hE m a] using ht

theorem prefix_limit_of_l1 (P Q:(n:ℕ)→(Fin n→V)→ℝ) (m:ℕ) (a:Fin m→V) (l:ℝ)
    (hQ:Tendsto (prefixReadout Q m a) atTop (𝓝 l))
    (hL1:Tendsto (fun n=>∑ y:Fin n→V,|P n y-Q n y|) atTop (𝓝 0)):
    Tendsto (prefixReadout P m a) atTop (𝓝 l) := by
  have hsh:Tendsto (fun n:ℕ=>m+n) atTop atTop:=by simpa [Nat.add_comm] using tendsto_add_atTop_nat m
  apply hQ.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun n=>dist_nonneg) _ (hL1.comp hsh)
  exact Eventually.of_forall fun n=>by
    rw [dist_comm,Real.dist_eq]
    exact prefixReadout_l1 P Q m a n

theorem actual_AC_prefix_limit {d:ℕ} (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ) (hU:Uᴴ*U=1)
    (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (m:ℕ) (a:Fin m→Fin d):
    Tendsto (prefixReadout (actualACWord U x E c s ν) m a) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal*prob (initialFrequency x) a+
        (1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*dephasedPosition U x E m a)) :=
  prefix_limit_of_l1 _ _ m a _
    (hybrid_prefix_limit U hU x E hu hv hE c hc s m a)
    (actual_AC_hybrid_l1 hd U hU x E hAlg hE hu hv c hc s ν hac)

#print axioms hybrid_prefix_limit
#print axioms prefix_limit_of_l1
#print axioms actual_AC_prefix_limit
end FractalTimeGrouping

