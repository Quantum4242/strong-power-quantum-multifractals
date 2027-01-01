import FractalTimeEmpiricalSampling

/-! All empirical-frequency moments of the actual fast sector converge
to the corresponding Cesàro prefix probabilities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalEmpirical FractalTimeCLT FractalIIDMoments
variable {V:Type*} [Fintype V] [DecidableEq V]

def fastWord (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (n:ℕ) (w:Fin n→V) : ℝ :=
  sectorProb U x E n (fastLabel (fun i=>Complex.normSq (U x i)) E c s n) w

lemma fastWord_nonneg (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ) (w:Fin n→V):
    0≤fastWord U x E c s n w := by
  unfold fastWord sectorProb
  exact sum_nonneg fun l _=>by split <;> simp [Complex.normSq_nonneg]

lemma fastWord_mass_le (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1) (c:ℕ→ℝ) (s:ℝ) (n:ℕ):
    (∑ w:Fin n→V,fastWord U x E c s n w)≤1 := by
  unfold fastWord
  rw [sectorProb_mass U hU]
  have he : (∑ w:Fin n→V,prob (fun i=>Complex.normSq (U x i)) w)=1 := by
    have hh:=expect_one (K:=Fin n) _ hu
    have hi : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ =
      (inferInstance : Fintype (Fin n→V)) := Subsingleton.elim _ _
    unfold FractalEmpirical.expect at hh
    rw [hi] at hh
    simpa using hh
  rw [←he]
  exact sum_le_sum fun w _=>by split <;> simp [prob_nonneg _ (fun i=>Complex.normSq_nonneg _) w]

lemma fastWord_perm (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ)
    (e:Equiv.Perm (Fin n)) (w:Fin n→V) :
    fastWord U x E c s n (w∘e)=fastWord U x E c s n w := by
  unfold fastWord sectorProb
  apply sum_congr rfl
  intro l _
  by_cases h:fastLabel (fun i=>Complex.normSq (U x i)) E c s n l
  · rw [if_pos h,if_pos h,wordGroup_entry,wordGroup_entry]
    rw [coherentWord_perm U x _ w e]
    intro v
    simp only [Function.comp_apply,Equiv.prod_comp e (fun i=>E (v i))]
  · simp [h]

lemma marginalEvent_split {m n:ℕ} (Q:(Fin (m+n)→V)→ℝ) (a:Fin m→V) :
    marginalEvent Q a (fun i=>finSumFinEquiv (Sum.inl i))=
      ∑ y:Fin n→V,Q (splitWordEquiv finSumFinEquiv (a,y)) := by
  classical
  unfold marginalEvent
  let F:=splitWordEquiv (V:=V) (finSumFinEquiv (m:=m) (n:=n))
  rw [←F.sum_comp (fun w=>Q w*(if w∘(fun i=>finSumFinEquiv (Sum.inl i))=a then 1 else 0)),
    Fintype.sum_prod_type]
  have he (a':Fin m→V) (y:Fin n→V) : (F (a',y) ∘ fun i=>finSumFinEquiv (Sum.inl i))=a' := by
    funext i
    exact splitWord_inl _ _ _ _
  simp_rw [he]
  rw [sum_eq_single a]
  · simp [F]
  · intro b _ hb; simp [hb]
  · simp

theorem fast_empirical_moment_limit (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hE:∀ i,E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ) (m:ℕ) (a:Fin m→V) :
    Tendsto (fun n=>∑ w:Fin n→V,fastWord U x E c s n w*prob (fun v=>empirical v w) a)
      atTop (𝓝 ((1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*dephasedPosition U x E m a)) := by
  let Q:=fastWord U x E c s
  let A:ℕ→ℝ:=fun n=>∑ w:Fin n→V,Q n w*prob (fun v=>empirical v w) a
  let B:ℕ→ℝ:=fun n=>∑ y:Fin n→V,Q (m+n) (splitWordEquiv finSumFinEquiv (a,y))
  have hb : Tendsto B atTop (𝓝 ((1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*dephasedPosition U x E m a)) :=
    fast_prefix_marginal_limit U hU x E hE hu hv c hc s m a
  have hbound : ∀ᶠ n:ℕ in atTop, |A (m+n)-B n|≤(m:ℝ)^2/((m+n:ℕ):ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hh := empirical_moment_prefix_error (J:=Fin m) (K:=Fin (m+n))
      (by simp; omega) (Q (m+n)) (fastWord_nonneg U x E c s _)
      (fastWord_mass_le U hU x E hu c s _) (fastWord_perm U x E c s _) a
      (fun i=>finSumFinEquiv (Sum.inl i))
      (fun _ _ he=>Sum.inl.inj (finSumFinEquiv.injective he))
    rw [marginalEvent_split] at hh
    simpa [A,B] using hh
  have hdiv : Tendsto (fun n:ℕ=>(m:ℝ)^2/((m+n:ℕ):ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (show Tendsto (fun n:ℕ=>m+n) atTop atTop from by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat m)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h).const_mul ((m:ℝ)^2)
  have herr : Tendsto (fun n:ℕ=>dist (A (m+n)) (B n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n=>dist_nonneg)
    · simpa only [Real.dist_eq] using hbound
    · exact hdiv
  have herr' : Tendsto (fun n:ℕ=>dist (B n) (A (m+n))) atTop (𝓝 0) := by
    simpa only [dist_comm] using herr
  have hadd := hb.congr_dist (f₂:=fun n=>A (m+n)) herr'
  change Tendsto A atTop _
  apply (tendsto_add_atTop_iff_nat m).mp
  simpa only [Nat.add_comm] using hadd

#print axioms fast_empirical_moment_limit
end FractalTimeGrouping
