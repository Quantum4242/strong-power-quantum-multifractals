import FractalTimeLocalLeak
noncomputable section
open Finset Classical
open scoped BigOperators Topology
namespace FractalTimeCLT
variable {X K:Type*} [Fintype X] [Fintype K] [DecidableEq X]

def hammingCount (x y:K→X):ℕ := (univ.filter fun i=>y i≠x i).card

theorem hammingCount_exp_sum (x:K→X) (t:ℝ):
    ∑ y:K→X,t^(hammingCount x y) =
      (1+((Fintype.card X:ℝ)-1)*t)^Fintype.card K := by
  have h (y:K→X):t^(hammingCount x y)=∏ i:K,if y i=x i then 1 else t:=by
    unfold hammingCount
    rw [←Finset.prod_const]
    rw [Finset.prod_filter]
    apply prod_congr rfl
    intro i hi
    by_cases h:y i=x i <;> simp [h]
  simp_rw [h]
  rw [←Fintype.prod_sum (fun i:K=>fun v:X=>if v=x i then (1:ℝ) else t)]
  have hsum (i:K):(∑ v:X,if v=x i then (1:ℝ) else t)=1+((Fintype.card X:ℝ)-1)*t:=by
    rw [←Finset.sum_erase_add _ _ (mem_univ (x i))]
    simp only [if_pos rfl]
    have he:(∑ v∈univ.erase (x i),if v=x i then (1:ℝ) else t)=
      (∑ _v∈univ.erase (x i),t):=by
      apply sum_congr rfl
      intro v hv
      simp [ne_of_mem_erase hv]
    rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (mem_univ (x i)),Finset.card_univ,Nat.cast_sub (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨x i⟩))]
    simp
    ring
  simp_rw [hsum]
  simp

theorem hamming_ball_exponential_bound (x:K→X) (r:ℕ) (t:ℝ) (ht:0<t) (ht1:t≤1):
    ((univ.filter fun y:K→X=>hammingCount x y≤r).card:ℝ)*t^r≤
      (1+((Fintype.card X:ℝ)-1)*t)^Fintype.card K := by
  rw [←hammingCount_exp_sum x t]
  calc
    _=∑ _y∈univ.filter (fun y:K→X=>hammingCount x y≤r),t^r:=by simp
    _≤∑ y∈univ.filter (fun y:K→X=>hammingCount x y≤r),t^(hammingCount x y):=by
      apply sum_le_sum
      intro y hy
      exact pow_le_pow_of_le_one ht.le ht1 (mem_filter.mp hy).2
    _≤∑ y:K→X,t^(hammingCount x y):=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _=>pow_nonneg ht.le _)

#print axioms hammingCount_exp_sum
#print axioms hamming_ball_exponential_bound
end FractalTimeCLT
