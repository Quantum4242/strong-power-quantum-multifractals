import FractalCylinderMarginal

/-! Cylinder convergence for global matching perturbations, including
the two ordinary families compared in the manuscript. Arbitrarily many
changed coordinates may be hidden in the unobserved tail. -/
noncomputable section
open Classical Finset Filter FractalSwitch
open scoped Topology
set_option maxHeartbeats 500000
namespace FractalCylinder

def cylinder {m n:ℕ} (y:Word m) : Finset (Word (m+n)) :=
    univ.filter (fun w=>∀ j:Fin m,w (Fin.castAdd n j)=y j)

lemma cylinder_sum {m n:ℕ} (y:Word m) (F:Word (m+n)→ℝ) :
    (∑ w∈cylinder (n:=n) y,F w)=∑ v:Word n,F (Fin.append y v) := by
  symm
  apply sum_bij (fun v _=>Fin.append y v)
  · intro v _
    simp [cylinder,Fin.append_left]
  · intro v _ z _ h
    funext i
    have hh:=congrFun h (Fin.natAdd m i)
    simpa only [Fin.append_right] using hh
  · intro w hw
    have h:∀ j:Fin m,w (Fin.castAdd n j)=y j := (mem_filter.mp hw).2
    let z:Word n:=fun j=>w (Fin.natAdd m j)
    refine ⟨z,mem_univ _,?_⟩
    rw [←show (fun j:Fin m=>w (Fin.castAdd n j))=y from funext h]
    exact Fin.append_castAdd_natAdd
  · intro v _
    rfl

theorem cylinder_P {m n:ℕ} (x y:Word m) (z:Word n) :
    (∑ w∈cylinder (n:=n) y,P (Fin.append x z) w)=P x y := by
  rw [cylinder_sum]
  exact actual_C4_append_marginal x y z

lemma residual_prefix {m n:ℕ} (d:Fin (m+n)→Bool)
    (hd:∀ j:Fin m,d (Fin.castAdd n j)=false) (w:Word (m+n)) (j:Fin m) :
    moveWord d (moveWord (plus (m+n)) w) (Fin.castAdd n j)=w (Fin.castAdd n j) := by
  change move (d (Fin.castAdd n j)) (move false (w (Fin.castAdd n j)))=w (Fin.castAdd n j)
  rw [hd]
  generalize w (Fin.castAdd n j)=a
  fin_cases a <;> decide

theorem cylinder_Q_error {m n:ℕ} (x y:Word m) (z:Word n) (d:Fin (m+n)→Bool)
    (hd:∀ j:Fin m,d (Fin.castAdd n j)=false) :
    |(∑ w∈cylinder (n:=n) y,Q d (Fin.append x z) w)-P x y|≤errorFactor (m+n) := by
  have hA (w:Word (m+n)) : w∈cylinder (n:=n) y ↔
      moveWord d (moveWord (plus (m+n)) w)∈cylinder (n:=n) y := by
    simp [cylinder,residual_prefix d hd]
  have h:=invisible_shift_event (m+n) d (Fin.append x z) (cylinder (n:=n) y) hA
  rw [cylinder_P] at h
  exact h

/-- The original depth-m probability is the weak cylinder limit for
any sequence of perturbed graphs whose exceptional matching
coordinates lie outside the first m factors. -/
theorem physical_weak_cylinder_limit (m:ℕ) (x y:Word m)
    (z:(n:ℕ)→Word n) (d:(n:ℕ)→Fin (m+n)→Bool)
    (hd:∀ n (j:Fin m), d n (Fin.castAdd n j)=false) :
    Tendsto (fun n=>∑ w∈cylinder (n:=n) y,Q (d n) (Fin.append x (z n)) w)
      atTop (𝓝 (P x y)) := by
  have hu : Tendsto (fun n:ℕ=> errorFactor (m+n)) atTop (𝓝 0) := by
    simpa [Function.comp_def,Nat.add_comm] using
      (errorFactor_zero.comp (tendsto_add_atTop_nat m))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ hu
  exact Eventually.of_forall fun n=>by
    rw [Real.norm_eq_abs]
    exact cylinder_Q_error x y (z n) (d n) (hd n)

/-- The odd example may be labeled with the single exceptional
coordinate last. Hence every fixed prefix eventually avoids it. -/
def lastShift (m n:ℕ) : Fin (m+(n+1))→Bool :=
  fun j=>decide (j.val=m+n)

theorem lastShift_prefix (m n:ℕ) (j:Fin m) :
    lastShift m n (Fin.castAdd (n+1) j)=false := by
  unfold lastShift
  apply decide_eq_false
  show j.val≠m+n
  have :=j.isLt
  omega

theorem odd_matching_weak (m:ℕ) (x y:Word m) (z:(n:ℕ)→Word (n+1)) :
    Tendsto (fun n=>∑ w∈cylinder (n:=n+1) y,
      Q (lastShift m n) (Fin.append x (z n)) w) atTop (𝓝 (P x y)) := by
  have hu : Tendsto (fun n:ℕ=>errorFactor (m+(n+1))) atTop (𝓝 0) := by
    simpa [Function.comp_def,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      (errorFactor_zero.comp (tendsto_add_atTop_nat (m+1)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ hu
  exact Eventually.of_forall fun n=>by
    rw [Real.norm_eq_abs]
    exact cylinder_Q_error x y (z n) (lastShift m n) (lastShift_prefix m n)

#print axioms cylinder_sum
#print axioms cylinder_P
#print axioms cylinder_Q_error
#print axioms physical_weak_cylinder_limit
#print axioms odd_matching_weak
end FractalCylinder
