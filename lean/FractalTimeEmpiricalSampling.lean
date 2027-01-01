import FractalTimePrefixLimit

/-! Sample a fixed number of coordinates of a finite exchangeable word.
Sampling with replacement is the iid empirical law; collisions among
the sampled coordinate indices cost at most m²/N. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Classical Filter
open scoped BigOperators Topology
namespace FractalTimeGrouping
open FractalEmpirical
variable {V J K:Type*} [Fintype V] [DecidableEq V] [Fintype J] [Fintype K]
variable [DecidableEq K]

def unif (K:Type*) [Fintype K] (_:K):ℝ := (Fintype.card K:ℝ)⁻¹
lemma unif_nonneg (i:K):0≤unif K i := by unfold unif; positivity
lemma unif_sum (hK:Fintype.card K≠0) : ∑ i,unif K i=1 := by
  unfold unif
  rw [sum_const,nsmul_eq_mul,card_univ,mul_inv_cancel₀]
  exact_mod_cast hK

lemma empirical_nonneg' (v:V) (w:K→V):0≤empirical v w := by
  unfold empirical indicator
  positivity

lemma empirical_moment_sampling (w:K→V) (a:J→V) :
    prob (fun v=>empirical v w) a =
      ∑ r:J→K, prob (unif K) r * (if w∘r=a then 1 else 0) := by
  have h:=expect_product (K:=J) (V:=K) (unif K)
    (fun i k => indicator (a i) (w k))
  unfold FractalEmpirical.expect at h
  have he (r:J→K) : (∏ i,indicator (a i) (w (r i)))=
      if w∘r=a then 1 else 0 := by
    by_cases hr:w∘r=a
    · have hh (i:J):w (r i)=a i:=congrFun hr i
      simp [indicator,hh,hr]
    · have hh:∃ i,w (r i)≠a i := by
        by_contra! hn
        exact hr (funext hn)
      obtain ⟨i,hi⟩:=hh
      rw [if_neg hr]
      exact prod_eq_zero (mem_univ i) (by simp [indicator,hi])
  simp_rw [he] at h
  rw [h]
  unfold prob
  apply prod_congr rfl
  intro i _
  unfold empirical unif
  rw [←mul_sum]
  ring

lemma unif_pair_collision (hK:Fintype.card K≠0) (i j:J) (hij:i≠j):
    (∑ r:J→K,prob (unif K) r*(if r i=r j then 1 else 0))=
      (Fintype.card K:ℝ)⁻¹ := by
  have he (r:J→K) : (if r i=r j then (1:ℝ) else 0)=
      ∑ a:K,indicator a (r i)*indicator a (r j) := by
    by_cases h:r i=r j
    · rw [if_pos h,sum_eq_single (r i)]
      · simp [indicator,h]
      · intro b _ hb; simp [indicator,Ne.symm hb]
      · simp
    · rw [if_neg h]
      symm
      apply sum_eq_zero
      intro b _
      by_cases h1:r i=b <;> by_cases h2:r j=b <;> simp_all [indicator]
  change FractalEmpirical.expect (unif K) (fun r:J→K=>if r i=r j then 1 else 0)=_
  simp_rw [he,expect_sum,distinct_coordinate_expect (unif K) (unif_sum hK) i j hij]
  have hs (a:K): (∑ k,unif K k*indicator a k)=unif K a:=by
    rw [sum_eq_single a]
    · simp [indicator]
    · intro b _ hb; simp [indicator,hb]
    · simp
  simp_rw [hs,unif]
  rw [sum_const,nsmul_eq_mul,card_univ]
  have hn:(Fintype.card K:ℝ)≠0:=by exact_mod_cast hK
  field_simp

def badSample (r:J→K):Prop := ¬Function.Injective r

lemma bad_sample_mass_bound (hK:Fintype.card K≠0):
    (∑ r:J→K,prob (unif K) r*(if badSample r then 1 else 0))≤
      (Fintype.card J:ℝ)^2/(Fintype.card K:ℝ) := by
  have hpoint (r:J→K): (if badSample r then (1:ℝ) else 0)≤
      ∑ i:J,∑ j:J,if i≠j ∧ r i=r j then 1 else 0 := by
    by_cases h:badSample r
    · unfold badSample at h
      obtain ⟨i,j,he,hn⟩:=Function.not_injective_iff.mp h
      have hinner (i:J):0≤∑ j:J,if i≠j ∧ r i=r j then (1:ℝ) else 0 :=
        sum_nonneg fun _ _=>by split <;> norm_num
      rw [if_pos (show badSample r from fun h=>hn (h he))]
      apply le_trans _ (single_le_sum (f:=fun i:J=>∑ j:J,if i≠j ∧ r i=r j then (1:ℝ) else 0)
        (fun i _=>hinner i) (mem_univ i))
      have hsingle := single_le_sum (f:=fun j:J=>if i≠j ∧ r i=r j then (1:ℝ) else 0)
        (fun j _=>by split <;> norm_num) (mem_univ j)
      simpa [hn,he] using hsingle
    · rw [if_neg h]
      exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>by split <;> norm_num
  change FractalEmpirical.expect (unif K) (fun r:J→K=>if badSample r then 1 else 0)≤_
  apply le_trans (expect_mono _ unif_nonneg _ _ hpoint)
  simp_rw [expect_sum]
  have hh (i j:J): FractalEmpirical.expect (unif K) (fun r:J→K=>if i≠j ∧ r i=r j then 1 else 0)≤
      (Fintype.card K:ℝ)⁻¹ := by
    by_cases he:i=j
    · subst j; simp [FractalEmpirical.expect]
    · have hne : i≠j := he
      unfold FractalEmpirical.expect
      calc
        _ = ∑ r:J→K,prob (unif K) r*(if r i=r j then 1 else 0) := by
          apply sum_congr rfl
          intro r _
          by_cases hr:r i=r j <;> simp [hne,hr]
        _ ≤ _ := le_of_eq (unif_pair_collision hK i j he)
  apply le_trans (sum_le_sum fun i _=>sum_le_sum fun j _=>hh i j)
  simp only [sum_const,nsmul_eq_mul,card_univ]
  ring_nf
  rfl

def marginalEvent (Q:(K→V)→ℝ) (a:J→V) (r:J→K) :ℝ :=
  ∑ w,Q w*(if w∘r=a then 1 else 0)

lemma marginal_nonneg (Q:(K→V)→ℝ) (hQ:∀ w,0≤Q w) (a:J→V) (r:J→K) :
    0≤marginalEvent Q a r := by
  exact sum_nonneg fun w _=>mul_nonneg (hQ w) (by split <;> norm_num)

lemma marginal_le_mass (Q:(K→V)→ℝ) (hQ:∀ w,0≤Q w) (a:J→V) (r:J→K) :
    marginalEvent Q a r≤∑ w,Q w := by
  apply sum_le_sum
  intro w _
  split <;> simp [hQ w]

lemma marginal_exchangeable (Q:(K→V)→ℝ)
    (hperm:∀ (e:Equiv.Perm K) w,Q (w∘e)=Q w)
    (a:J→V) (r t:J→K) (hr:Function.Injective r) (ht:Function.Injective t):
    marginalEvent Q a r=marginalEvent Q a t := by
  obtain ⟨σ,hσ⟩:=Equiv.Perm.exists_extending_pair r t hr ht
  let F: (K→V) ≃ (K→V) := Equiv.piCongrLeft (fun _:K=>V) σ.symm
  have hf (w:K→V):F w=w∘σ := by funext i; simp [F,Function.comp_def,Equiv.piCongrLeft_apply]
  unfold marginalEvent
  rw [←F.sum_comp (fun w=>Q w*(if w∘r=a then 1 else 0))]
  apply sum_congr rfl
  intro w _
  rw [hf,hperm]
  have he: (w∘σ)∘r=w∘t := by funext i; simp [Function.comp_def,hσ]
  rw [he]

theorem empirical_moment_prefix_error (hK:Fintype.card K≠0)
    (Q:(K→V)→ℝ) (hQ:∀ w,0≤Q w) (hQ1:∑ w,Q w≤1)
    (hperm:∀ (e:Equiv.Perm K) w,Q (w∘e)=Q w)
    (a:J→V) (r:J→K) (hr:Function.Injective r):
    |(∑ w,Q w*prob (fun v=>empirical v w) a)-marginalEvent Q a r|≤
      (Fintype.card J:ℝ)^2/(Fintype.card K:ℝ) := by
  have hs : (∑ t:J→K,prob (unif K) t)=1 := by
    simpa [FractalEmpirical.expect] using (expect_one (K:=J) (unif K) (unif_sum hK))
  simp_rw [empirical_moment_sampling,mul_sum]
  rw [sum_comm]
  have he (t:J→K) : (∑ w:K→V,Q w*(prob (unif K) t*(if w∘t=a then 1 else 0))) =
      prob (unif K) t*marginalEvent Q a t := by
    unfold marginalEvent
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    ring
  simp_rw [he]
  rw [←one_mul (marginalEvent Q a r),←hs,sum_mul,←sum_sub_distrib]
  simp_rw [←mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul,abs_of_nonneg (prob_nonneg _ unif_nonneg _)]
  apply le_trans _ (bad_sample_mass_bound (J:=J) hK)
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg _ unif_nonneg _)
  by_cases ht:Function.Injective t
  · simp [badSample,ht,marginal_exchangeable Q hperm a t r ht hr]
  · rw [if_pos (show badSample t from ht)]
    apply abs_le.mpr
    constructor <;> linarith [marginal_nonneg Q hQ a t,marginal_nonneg Q hQ a r,
      marginal_le_mass Q hQ a t,marginal_le_mass Q hQ a r]

#print axioms empirical_moment_sampling
#print axioms bad_sample_mass_bound
#print axioms empirical_moment_prefix_error
end FractalTimeGrouping
