import FractalTimeLocalLeak
noncomputable section
open Finset Classical Filter
open scoped BigOperators Topology
namespace FractalTimeCLT
variable {X K : Type*} [Fintype X] [Fintype K] [DecidableEq X]

def mismatch (x y:K→X):ℝ:=∑ i,if y i=x i then 0 else 1

def eventMass {A:Type*} [Fintype A] (p:A→ℝ) (P:A→Prop) [DecidablePred P]:ℝ:=
  ∑ x,if P x then p x else 0

theorem mismatch_nonneg (x y:K→X):0≤mismatch x y:=by
  unfold mismatch
  exact sum_nonneg fun i _=>by split_ifs <;> norm_num

theorem hamming_markov (p:(K→X)→ℝ) (hp:∀ y,0≤p y) (x:K→X) (r:ℝ) (hr:0<r):
    r*eventMass p (fun y=>r≤mismatch x y)≤
      ∑ i:K,eventMass p (fun y=>y i≠x i) := by
  unfold eventMass
  rw [mul_sum,sum_comm]
  apply sum_le_sum
  intro y hy
  by_cases h:r≤mismatch x y
  · rw [if_pos h]
    have he:(∑ i:K,if y i≠x i then p y else 0)=p y*mismatch x y:=by
      unfold mismatch
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      by_cases h:y i=x i <;> simp [h]
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left h (hp y)]
  · rw [if_neg h,mul_zero]
    exact sum_nonneg fun i _=>by split_ifs <;> simp [hp]

theorem eventMass_complement {A:Type*} [Fintype A] (p:A→ℝ) (P:A→Prop) [DecidablePred P]:
    eventMass p P+eventMass p (fun x=>¬P x)=∑ x,p x := by
  unfold eventMass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases h:P x <;> simp [h]

theorem eventMass_le_l1 {A:Type*} [Fintype A] (p q:A→ℝ) (P:A→Prop) [DecidablePred P]:
    |eventMass p P-eventMass q P|≤∑ x,|p x-q x| := by
  unfold eventMass
  rw [←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x hx
  by_cases h:P x <;> simp [h]

theorem half_l1_ge_event {A:Type*} [Fintype A] (p q:A→ℝ)
    (hs:∑ x,p x=∑ x,q x) (P:A→Prop) [DecidablePred P]:
    eventMass p P-eventMass q P≤(∑ x,|p x-q x|)/2 := by
  have h₁:=eventMass_complement p P
  have h₂:=eventMass_complement q P
  have hsum:(∑ x,|p x-q x|)≥
      |eventMass p P-eventMass q P|+
      |eventMass p (fun x=>¬P x)-eventMass q (fun x=>¬P x)|:=by
    unfold eventMass
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x hx
    by_cases h:P x <;> simp [h]
  have he:eventMass p (fun x=>¬P x)-eventMass q (fun x=>¬P x) =
      -(eventMass p P-eventMass q P):=by linarith
  rw [he,abs_neg] at hsum
  linarith [le_abs_self (eventMass p P-eventMass q P)]

#print axioms hamming_markov
#print axioms eventMass_complement
#print axioms eventMass_le_l1
#print axioms half_l1_ge_event
theorem disjoint_block_ball {I J:Type*} [Fintype I] [Fintype J]
    (p:((I×J)→X)→ℝ) (hp:∀ y,0≤p y) (x:(I×J)→X)
    (r κ:ℝ) (hr:r<(Fintype.card I:ℝ))
    (hblock:∀ i:I,eventMass p (fun y=>∀ j:J,y (i,j)=x (i,j))≤κ):
    ((Fintype.card I:ℝ)-r)*eventMass p (fun y=>mismatch x y≤r)≤
      (Fintype.card I:ℝ)*κ := by
  calc
    _≤∑ i:I,eventMass p (fun y=>∀ j:J,y (i,j)=x (i,j)):=by
      unfold eventMass
      rw [mul_sum,sum_comm]
      apply sum_le_sum
      intro y hy
      by_cases h:mismatch x y≤r
      · rw [if_pos h]
        have he:(∑ i:I,if (∀ j:J,y (i,j)=x (i,j)) then p y else 0)=
            p y*∑ i:I,if (∀ j:J,y (i,j)=x (i,j)) then 1 else 0:=by
          rw [mul_sum]
          apply sum_congr rfl
          intro i hi
          split_ifs <;> simp
        rw [he]
        have hb:(Fintype.card I:ℝ)-(∑ i:I,if (∀ j:J,y (i,j)=x (i,j)) then 1 else 0)≤mismatch x y:=by
          unfold mismatch
          rw [Fintype.sum_prod_type]
          have he:(Fintype.card I:ℝ)=∑ _i:I,(1:ℝ):=by simp
          rw [he,←sum_sub_distrib]
          apply sum_le_sum
          intro i hi
          by_cases hh:∀ j:J,y (i,j)=x (i,j)
          · simp [hh]
          · push_neg at hh
            obtain ⟨j,hj⟩:=hh
            have hn : ¬∀ j:J,y (i,j)=x (i,j) := fun h=>hj (h j)
            rw [if_neg hn, sub_zero]
            have hs:(∑ j:J,if y (i,j)=x (i,j) then (0:ℝ) else 1)≥
              (if y (i,j)=x (i,j) then 0 else 1):=
                single_le_sum (f:=fun k:J=>if y (i,k)=x (i,k) then (0:ℝ) else 1) (fun k _=>by split_ifs <;> norm_num) (mem_univ j)
            simpa [hj] using hs
        rw [mul_comm ((Fintype.card I:ℝ)-r)]
        exact mul_le_mul_of_nonneg_left (by linarith) (hp y)
      · rw [if_neg h,mul_zero]
        exact sum_nonneg fun i _=>by split_ifs <;> simp [hp]
    _≤∑ _i:I,κ:=sum_le_sum fun i _=>hblock i
    _=_:=by simp

theorem mixture_tv_sandwich {A:Type*} [Fintype A] (s d f:A→ℝ)
    (hs:∀ x,0≤s x) (hd:∀ x,0≤d x) (hm:(∑ x,s x)=(∑ x,d x))
    (P:A→Prop) [DecidablePred P]:
    (∑ x,s x)-eventMass s (fun x=>¬P x)-eventMass d P≤
      (∑ x,|(s x+f x)-(d x+f x)|)/2 ∧
      (∑ x,|(s x+f x)-(d x+f x)|)/2≤∑ x,s x := by
  constructor
  · have hsum:(∑ x,(s x+f x))=(∑ x,(d x+f x)):=by
      rw [sum_add_distrib,sum_add_distrib,hm]
    have h:=half_l1_ge_event (fun x=>s x+f x) (fun x=>d x+f x) hsum P
    have he:∀ g:A→ℝ,eventMass (fun x=>g x+f x) P=eventMass g P+eventMass f P:=by
      intro g
      unfold eventMass
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      split_ifs <;> simp
    rw [he,he] at h
    linarith [eventMass_complement s P]
  · simp only [add_sub_add_right_eq_sub]
    have h:(∑ x,|s x-d x|)≤(∑ x,(s x+d x)):=by
      apply sum_le_sum
      intro x hx
      exact abs_le.mpr ⟨by linarith [hs x],by linarith [hd x]⟩
    rw [sum_add_distrib,←hm] at h
    linarith

#print axioms disjoint_block_ball
#print axioms mixture_tv_sandwich
end FractalTimeCLT
