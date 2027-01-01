import FractalC4Limit

/-! The return of a C4 power with one matching. The extra collisions
are controlled by the mean reciprocal magnitude of the old energy. -/
noncomputable section
open FractalC4Limit FractalSignedLattice FractalC4Gap FractalPhysical FractalLatticeMoment
open Finset Real Filter
open scoped Topology
namespace FractalSwitch
abbrev Word (n : ℕ) := Fin n → Fin 4
variable {n : ℕ}
def w (u : Word n) := wordWeight p u
def q (u : Word n) := energy c4Lam u
def sign (i : Fin 4) : ℝ := ![1,-1,-1,1] i
def flip (i : Fin 4) : ℝ := ![1,-1,1,-1] i
def even (u : Word n) := ∏ i, sign (u i)
def odd (u : Word (n+1)) := even u * flip (u 0)

lemma w_const (u : Word n) : w u = (1/4:ℝ)^n := by simp [w,wordWeight,p]
lemma w_pos (u : Word n) : 0 < w u := by rw [w_const]; positivity
lemma w_sum (n : ℕ) : ∑ u : Word n, w u = 1 := by
  unfold w wordWeight
  rw [←Fintype.prod_sum (fun _ : Fin n => p)]
  simp [mass]

lemma q_ne (u : Word n) : q u ≠ 0 := by
  obtain ⟨s,k,h⟩ := c4_product_signed u
  change (∏ i, c4Lam (u i)) ≠ 0
  rw [h]
  cases s <;> simp [signedPow]

lemma even_abs (u : Word n) : |even u| = 1 := by
  have h (i : Fin 4) : |sign i| = 1 := by fin_cases i <;> norm_num [sign]
  simp [even,abs_prod,h]
lemma odd_abs (u : Word (n+1)) : |odd u| = 1 := by
  have h (i : Fin 4) : |flip i| = 1 := by fin_cases i <;> norm_num [flip]
  rw [odd,abs_mul,even_abs,h,one_mul]

/-- The even matching does not split any product energy.
Digitwise its sign equals minus the energy modulo four. -/
theorem even_determined (u v : Word n) (he : q u = q v) : even u = even v := by
  let A : Fin 4 → ℤ := ![3,1,1,-1]
  let B : Fin 4 → ℤ := ![1,-1,-1,1]
  have hA (i : Fin 4) : (A i:ℝ) = c4Lam i := by fin_cases i <;> norm_num [A,c4Lam]
  have hB (i : Fin 4) : (B i:ℝ) = sign i := by fin_cases i <;> norm_num [B,sign]
  have h4 (i : Fin 4) : (B i:ZMod 4) = -(A i:ZMod 4) := by unfold A B; revert i; decide
  let b := fun x : Word n => ∏ i, B (x i)
  have hb (x : Word n) : (b x:ℝ) = even x := by simp [b,even,hB]
  have hq : (∏ i,A (u i)) = ∏ i,A (v i) := by
    apply Int.cast_injective (α:=ℝ)
    push_cast; simp_rw [hA]; exact he
  have hh (x : Word n) : (b x:ZMod 4) = (-1)^n * ((∏ i,A (x i) : ℤ):ZMod 4) := by
    simp [b,h4,Finset.prod_neg]
  have heq : (b u:ZMod 4) = (b v:ZMod 4) := by rw [hh,hh,hq]
  have hpm (x : Word n) : b x = 1 ∨ b x = -1 := by
    have h := even_abs x
    rw [←hb] at h
    exact_mod_cast (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h
  rw [←hb,←hb]
  rcases hpm u with hu|hu <;> rcases hpm v with hv|hv <;> rw [hu,hv] at heq ⊢
  all_goals exact (by revert heq; decide)

def pair {S : Type*} [Fintype S] (P : S → S → Prop) [DecidableRel P] (b : S → ℝ) :=
  ∑ u, ∑ v, if P u v then b u * b v else 0
def fine (s : Word n → ℝ) := pair (fun u v => q u = q v ∧ s u = s v) w
def shifted (s : Word n → ℝ) (u : Word n) := q u - 1 + s u
def ret (s : Word n → ℝ) := pair (fun u v => shifted s u = shifted s v) w

lemma grid (n : ℕ) : pair (fun u v : Word n => q u = q v) w = c4GridMoment n := by
  rw [c4GridMoment_collision]
  rfl

lemma even_fine (n : ℕ) : fine (even (n:=n)) = c4GridMoment n := by
  rw [←grid]
  unfold fine pair
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp [and_iff_left_of_imp (even_determined u v)]

lemma reciprocal (n : ℕ) : ∑ u : Word n, w u / |q u| = (5/6:ℝ)^n := by
  have h : (∑ i, p i / |c4Lam i|) = (5/6:ℝ) := by
    norm_num [p,c4Lam,Fin.sum_univ_succ]
  unfold w q wordWeight energy
  simp_rw [abs_prod,←Finset.prod_div_distrib]
  rw [←Fintype.prod_sum (fun _ : Fin n => fun i => p i / |c4Lam i|)]
  simp [h,div_pow]

theorem sandwich (s : Word n → ℝ) (hs : ∀ u, |s u| = 1) :
    fine s ≤ ret s ∧ ret s ≤ fine s + 3*(5/6:ℝ)^n := by
  have he (u v : Word n) (h : q u = q v ∧ s u = s v) : shifted s u = shifted s v := by
    simp [shifted,h.1,h.2]
  constructor
  · apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    split
    next h => rw [ite_eq_left (he u v h)]
    · split <;> first | exact le_rfl | exact (mul_pos (w_pos _) (w_pos _)).le
  have err : 3*(5/6:ℝ)^n = ∑ u : Word n, ∑ v : Word n, 3*(w u/|q u|)*w v := by
    simp_rw [←mul_sum,w_sum,mul_one,←mul_sum,reciprocal]
  unfold ret fine pair
  rw [err,←sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro v _
  have hu := w_pos u
  have hv := w_pos v
  by_cases h : shifted s u = shifted s v
  · rw [ite_eq_left h]
    by_cases hq : q u = q v
    · have heq : s u = s v := by simpa [shifted,hq] using h
      rw [ite_eq_left (And.intro hq heq)]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right (fun h => hq h.1),zero_add]
    have hg : 2/3 * max |q u| |q v| ≤ |q u-q v| := by
      simpa [q,energy] using c4_normalized_gap u v 1 one_pos (by simpa [q,energy] using hq)
    have hd : |q u-q v| ≤ 2 := by
      rw [show q u-q v = s v-s u by unfold shifted at h; linarith]
      exact (abs_sub _ _).trans (by rw [hs,hs];norm_num)
    have hb : |q u| ≤ 3 := by linarith [le_max_left |q u| |q v|]
    apply mul_le_mul_of_nonneg_right _ hv.le
    rw [←mul_div_assoc,le_div_iff₀ (abs_pos.mpr (q_ne _)),mul_comm 3]
    exact mul_le_mul_of_nonneg_left hb hu.le
  · rw [ite_eq_right h]
    split <;> positivity

#print axioms even_determined
#print axioms even_fine
#print axioms reciprocal
#print axioms sandwich
end FractalSwitch
