import FractalLag

noncomputable section
open Finset Filter FractalPhysical FractalCesaro FractalCharacteristicPeak FractalC4Gap Real
open scoped Topology
namespace FractalSwitch
variable {n : ℕ}

def perm : Fin 4 → Fin 4 := ![1,0,3,2]
def turn (j : Fin n) (u : Word n) : Word n := Function.update u j (perm (u j))
lemma twice (j : Fin n) (u : Word n) : turn j (turn j u) = u := by
  have hp (i : Fin 4) : perm (perm i) = i := by revert i; decide
  simp [turn,hp]
def turnEquiv (j : Fin n) : Word n ≃ Word n :=
  ⟨turn j,turn j,twice j,twice j⟩

theorem target_bias (j : Fin n) (c : ℝ) : ∑ y : Word n, flip (y j)*c = 0 := by
  let f := fun y : Word n => flip (y j)*c
  have h (y : Word n) : f (turnEquiv j y) = -f y := by
    have hh (i : Fin 4) : flip (perm i) = -flip i := by fin_cases i <;> norm_num [flip,perm]
    change flip (turn j y j)*c = -(flip (y j)*c)
    simp [turn,hh]
  have hh := (turnEquiv j).sum_comp f
  simp_rw [h,sum_neg_distrib] at hh
  change ∑ y, f y = 0
  linarith

def rest (j : Fin n) (u : Word n) := ∏ i ∈ univ.erase j, c4Lam (u i)

lemma lag_gap (j : Fin n) (d : Fin n → Bool) (hd : d j = false) (u : Word n) :
    newEnergy d u - newEnergy d (lag j u) =
      (c4Lam (u j)-c4Lam (3-u j))*rest j u := by
  have he : shiftSign d (lag j u) = shiftSign d u := by
    apply prod_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i
      simp [lag,twist,hd,eig]
      generalize u j = a
      fin_cases a <;> norm_num [sign]
    · simp [lag,twist,hi]
  have hr : rest j (lag j u) = rest j u := by
    apply prod_congr rfl
    intro i hi
    simp [lag,twist,(mem_erase.mp hi).1]
  have hq (v : Word n) : energy c4Lam v = c4Lam (v j) * rest j v :=
    (mul_prod_erase _ (fun i => c4Lam (v i)) (mem_univ j)).symm
  rw [newEnergy,newEnergy,he,hq,hq,hr,show lag j u j = 3-u j by simp [lag,twist]]
  ring

theorem forced (j : Fin n) (d : Fin n → Bool) (hd : d j = false) (t : ℝ) :
    (1/4:ℝ)^n * cos (2*t)^2 ≤ bias j d t := by
  let f := fun u : Word n => cos ((newEnergy d u - newEnergy d (lag j u))*t)
  have he (u : Word n) : f u + f (turnEquiv j u) = 2*cos (2*(rest j u*t))^2 := by
    have hr : rest j (turnEquiv j u) = rest j u := by
      apply prod_congr rfl
      intro i hi
      change c4Lam (turn j u i) = _
      simp [turn,(mem_erase.mp hi).1]
    have ht : turnEquiv j u j = perm (u j) := Function.update_self _ _ _
    unfold f
    rw [lag_gap j d hd,lag_gap j d hd,hr,ht]
    have hh : cos (4 * rest j u * t) = 2*cos (2*(rest j u*t))^2 - 1 := by
      rw [show 4 * rest j u * t = 2 * (2*(rest j u*t)) by ring,cos_two_mul]
    generalize u j = a
    fin_cases a <;> norm_num [c4Lam,perm,hh]
  have hh : (∑ u, f u) = ∑ u, cos (2*(rest j u*t))^2 := by
    have ha := sum_congr (s₁:=univ) rfl (fun u _ => he u)
    rw [sum_add_distrib,(turnEquiv j).sum_comp f,←mul_sum] at ha
    linarith
  rw [lag_formula]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ ∑ u, f u
  rw [hh]
  let z : Word n := fun _ => 1
  have hz : rest j z = 1 := by simp [rest,z,c4Lam]
  simpa only [hz,one_mul] using single_le_sum (f:=fun u => cos (2*(rest j u*t))^2)
    (fun _ _ => sq_nonneg _) (mem_univ z)

#print axioms target_bias
#print axioms lag_gap
#print axioms forced
end FractalSwitch
