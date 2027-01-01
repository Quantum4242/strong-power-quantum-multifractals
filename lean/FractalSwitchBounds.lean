import FractalSwitchCollision

noncomputable section
open FractalSignedLattice FractalC4Gap FractalPhysical FractalLatticeMoment
open Finset Real Filter
open scoped Topology
namespace FractalSwitch
variable {S : Type*} [Fintype S] {n : ℕ}

def cross (E F : S → ℝ) (b : S → ℝ) := pair (fun i j => E i = F j) b
def atom (E b : S → ℝ) (x : ℝ) := ∑ i, if E i = x then b i else 0

lemma expand (E F b : S → ℝ) (s : Finset ℝ) (hs : ∀ i, E i ∈ s) :
    cross E F b = ∑ x ∈ s, atom E b x * atom F b x := by
  unfold atom cross pair
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s:=s)]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (E i)]
  · by_cases h : E i = F j
    · simp [h]
    · simp [h,Ne.symm h]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp [hs]

lemma cross_nn (E b : S → ℝ) : 0 ≤ cross E E b := by
  rw [expand E E b (univ.image E) (fun i => mem_image_of_mem _ (mem_univ i))]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

lemma cross_bound (E F b : S → ℝ) :
    2*cross E F b ≤ cross E E b + cross F F b := by
  let s := univ.image E ∪ univ.image F
  have he (i : S) : E i ∈ s := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hf (i : S) : F i ∈ s := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  rw [expand E F b s he,expand E E b s he,expand F F b s hf,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (atom E b x - atom F b x)]

theorem lower (s : Word n → ℝ) (hs : ∀ u, |s u| = 1) :
    c4GridMoment n / 2 ≤ fine s := by
  have he : 2*fine s = c4GridMoment n + cross q q (fun u : Word n => s u * w u) := by
    rw [←grid]
    unfold fine cross pair
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases h : q u = q v
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hs u) with hu|hu <;>
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hs v) with hv|hv <;>
          norm_num [h,hu,hv] <;> ring
    · simp [h]
  linarith [cross_nn q (fun u : Word n => s u * w u)]

def prepend (i : Fin 4) (u : Word n) : Word (n+1) := Fin.cons i u
lemma sum_prepend (f : Word (n+1) → ℝ) :
    ∑ u, f u = ∑ i : Fin 4, ∑ v : Word n, f (prepend i v) := by
  rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Fin 4)).sum_comp f,Fintype.sum_prod_type]
  rfl
lemma prep_q (i : Fin 4) (u : Word n) : q (prepend i u) = c4Lam i * q u := by
  simp [q,energy,prepend,Fin.prod_univ_succ]
lemma prep_w (i : Fin 4) (u : Word n) : w (prepend i u) = w u / 4 := by
  rw [w_const,w_const,pow_succ]; ring

lemma odd_test (u v : Word (n+1)) :
    (q u = q v ∧ odd u = odd v) ↔ (q u = q v ∧ flip (u 0) = flip (v 0)) := by
  by_cases h : q u = q v
  · have hn : even v ≠ 0 := fun e => by have := even_abs v; simp [e] at this
    simp [h,odd,even_determined u v h,mul_right_inj' hn]
  · simp [h]

lemma slice (i j : Fin 4) (n : ℕ) :
    cross (fun u : Word n => q (prepend i u)) (fun u => q (prepend j u)) w ≤ c4GridMoment n := by
  have h (k : Fin 4) : cross (fun u : Word n => q (prepend k u))
      (fun u => q (prepend k u)) w = c4GridMoment n := by
    have hn : c4Lam k ≠ 0 := by fin_cases k <;> norm_num [c4Lam]
    rw [←grid]
    simp [cross,pair,prep_q,mul_right_inj' hn]
  have hh := cross_bound (fun u : Word n => q (prepend i u)) (fun u => q (prepend j u)) w
  rw [h,h] at hh
  linarith

theorem upper (n : ℕ) : fine (odd (n:=n)) ≤ c4GridMoment n / 2 := by
  let f := fun (u v : Word (n+1)) =>
    if q u = q v ∧ odd u = odd v then w u * w v else 0
  have h (i j : Fin 4) :
      (∑ u : Word n, ∑ v : Word n, f (prepend i u) (prepend j v)) ≤
      if flip i = flip j then c4GridMoment n / 16 else 0 := by
    simp only [f,odd_test,show ∀ (i : Fin 4) (u : Word n), prepend i u 0 = i by
      intro k x; simp [prepend],prep_w]
    by_cases hh : flip i = flip j
    · simp only [hh,and_true,ite_true]
      refine le_trans ?_ (div_le_div_of_nonneg_right (slice i j n) (by norm_num : (0:ℝ) ≤ 16))
      unfold cross pair
      simp_rw [Finset.sum_div]
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      split <;> exact le_of_eq (by ring)
    · simp [hh]
  change (∑ u, ∑ v, f u v) ≤ _
  rw [sum_prepend]
  simp_rw [sum_prepend (n:=n) (fun v => f _ v)]
  have hc : (∑ i : Fin 4, ∑ j : Fin 4,
      if flip i = flip j then c4GridMoment n / 16 else 0) = c4GridMoment n / 2 := by
    norm_num [Fin.sum_univ_succ,flip]; ring
  rw [←hc]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  exact sum_le_sum fun j _ => h i j

#print axioms cross_bound
#print axioms lower
#print axioms odd_test
#print axioms upper
end FractalSwitch
