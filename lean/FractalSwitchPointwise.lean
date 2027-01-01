import FractalSwitchEntropy

/-! The low-energy collision estimate in Supplement E §3.
The weights here are signed physical projector amplitudes, not return
probabilities. All sums are finite and no enumeration in depth is used. -/
noncomputable section
open Classical Finset FractalC4Gap FractalPhysical FractalCesaro FractalProduct
open CyclePilotMatrix Filter
open scoped ComplexConjugate Topology
set_option maxHeartbeats 500000
namespace FractalSwitch
section Collision
variable {S : Type*} [Fintype S]

def wCross (E F : S → ℝ) (b c : S → ℝ) :=
  ∑ u, ∑ v, if E u = F v then b u*c v else 0
def collision (E b : S → ℝ) := wCross E E b b

lemma wCross_expand (E F b c : S → ℝ) (A : Finset ℝ) (hA : ∀ u, E u ∈ A) :
    wCross E F b c = ∑ z ∈ A, atom E b z * atom F c z := by
  unfold wCross atom
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s:=A)]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (E u)]
  · by_cases h:E u=F v <;> simp [h,Ne.symm]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp [hA]

lemma wCross_symm (E F b c : S → ℝ) :
    wCross E F b c = wCross F E c b := by
  unfold wCross
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp [eq_comm, mul_comm]

lemma wCross_abs (E F b c : S → ℝ) :
    |2*wCross E F b c| ≤ collision E b+collision F c := by
  let A := univ.image E ∪ univ.image F
  have he (i:S) : E i ∈ A := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hf (i:S) : F i ∈ A := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  rw [wCross_expand E F b c A he,collision,collision,
    wCross_expand E E b b A he,wCross_expand F F c c A hf,mul_sum,←sum_add_distrib]
  apply abs_le.mpr
  constructor
  · rw [←sum_neg_distrib]
    apply sum_le_sum
    intro z _
    nlinarith [sq_nonneg (atom E b z+atom F c z)]
  · apply sum_le_sum
    intro z _
    nlinarith [sq_nonneg (atom E b z-atom F c z)]

lemma collision_nonneg (E b : S → ℝ) : 0≤collision E b := by
  rw [collision,wCross_expand E E b b (univ.image E) (fun i => mem_image_of_mem _ (mem_univ i))]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

def part (s b : S → ℝ) (a : ℝ) (u:S) := if s u=a then b u else 0

lemma collision_split (E s b : S → ℝ) (hs : ∀ u, s u=1∨s u= -1) :
    collision E (part s b 1) + collision E (part s b (-1)) =
      (collision E b + collision E (fun u=>s u*b u))/2 := by
  unfold collision wCross
  rw [←sum_add_distrib,←sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro u _
  rw [←sum_add_distrib,←sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro v _
  by_cases h : E u=E v
  · rcases hs u with hu|hu <;> rcases hs v with hv|hv <;> norm_num [part,h,hu,hv]
  · simp [h]

lemma collision_shift_expand (E s b : S → ℝ) (hs : ∀ u, s u=1∨s u= -1) :
    collision (fun u=> E u-1+s u) b =
      collision E (part s b 1) + collision E (part s b (-1)) +
      2*wCross E (fun u=>E u-2) (part s b 1) (part s b (-1)) := by
  have hcomm := wCross_symm E (fun u=>E u-2) (part s b 1) (part s b (-1))
  rw [two_mul]
  nth_rw 2 [hcomm]
  rw [←add_assoc]
  unfold collision wCross
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rcases hs u with hu|hu <;> rcases hs v with hv|hv <;> norm_num [part,hu,hv,show ∀ a:ℝ, a-1+(-1)=a-2 by intro a; ring]

def low (E b : S→ℝ) (u:S) := if |E u|≤3 then b u else 0

lemma wCross_low (E s b : S→ℝ) (hg : ∀ u v, E u ≠ E v →
    (2/3:ℝ)*max |E u| |E v| ≤ |E u-E v|) :
    wCross E (fun u=>E u-2) (part s b 1) (part s b (-1)) =
      wCross E (fun u=>E u-2) (part s (low E b) 1) (part s (low E b) (-1)) := by
  unfold wCross
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases h:E u=E v-2
  · have hne:E u≠E v := by intro ha; linarith
    have hh:=hg u v hne
    have he: |E u-E v|=2 := by rw [show E u-E v= -2 by linarith]; norm_num
    rw [he] at hh
    have hu:|E u|≤3 := by linarith [le_max_left |E u| |E v|]
    have hv:|E v|≤3 := by linarith [le_max_right |E u| |E v|]
    rw [ite_eq_left h,ite_eq_left h]
    simp [part,low,hu,hv]
  · simp [h]

lemma collision_common_shift (E b : S→ℝ) (a:ℝ) :
    collision (fun u=>E u-a) b=collision E b := by
  unfold collision wCross
  simp

theorem collision_low_error (E s b : S → ℝ) (hs : ∀ u, s u=1∨s u= -1)
    (hg : ∀ u v, E u≠E v → (2/3:ℝ)*max |E u| |E v| ≤ |E u-E v|) :
    |collision (fun u=>E u-1+s u) b -
       (collision E b+collision E (fun u=>s u*b u))/2| ≤
       (collision E (low E b)+collision E (fun u=>s u*low E b u))/2 := by
  rw [collision_shift_expand E s b hs,collision_split E s b hs,add_sub_cancel_left,
    wCross_low E s b hg,←collision_split E s (low E b) hs,←collision_common_shift E (part s (low E b) (-1)) 2]
  exact wCross_abs _ _ _ _
#print axioms wCross_expand
#print axioms wCross_abs
#print axioms collision_split
#print axioms wCross_low
#print axioms collision_low_error
end Collision
end FractalSwitch
