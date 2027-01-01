import FractalC4Relative

/-! Consequences of the uniform pointwise relative error, including
an exponentially convergent bound on every event and the all-opposite
matching. -/
noncomputable section
open Classical Finset Filter FractalPhysical FractalC4Gap
open scoped Topology
namespace FractalSwitch

theorem errorFactor_zero : Tendsto errorFactor atTop (𝓝 0) := by
  have h (k:ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k
    (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3/4:ℝ)<1)
  have hh := ((h 0).add (h 1)).add ((h 2).add (h 3))
  simp only [add_zero] at hh
  refine hh.congr ?_
  intro n
  unfold errorFactor
  ring

variable {K:Type*} [Fintype K]
def midpoint (d:K→Bool) (x y:K→Fin 4) := (P x y+P x (moveWord d y))/2

lemma midpoint_nonneg (d:K→Bool) (x y:K→Fin 4) : 0≤midpoint d x y := by
  unfold midpoint
  exact div_nonneg (add_nonneg (P_nonneg' _ _) (P_nonneg' _ _)) (by norm_num)

lemma midpoint_sum (d:K→Bool) (x:K→Fin 4) : ∑ y,midpoint d x y=1 := by
  unfold midpoint
  rw [←sum_div, sum_add_distrib, show (∑ y,P x (moveWord d y))=∑ y,P x y from (matchingEquiv d).sum_comp _,
    P_sum]
  norm_num

theorem total_pointwise_error (d:K→Bool) (x:K→Fin 4) :
    ∑ y,|Q d x y-midpoint d x y|≤errorFactor (Fintype.card K) := by
  calc
    _≤∑ y,errorFactor (Fintype.card K)*midpoint d x y :=
      sum_le_sum fun y _=>Q_relative d x y
    _=_ := by rw [←mul_sum,midpoint_sum,mul_one]

theorem event_error (d:K→Bool) (x:K→Fin 4) (A:Finset (K→Fin 4)) :
    |(∑ y∈A,Q d x y)-(∑ y∈A,midpoint d x y)|≤errorFactor (Fintype.card K) := by
  rw [←sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _=>abs_nonneg _)).trans
      (total_pointwise_error d x))

lemma P_even (n:ℕ) (x y:Word n) :
    P x (moveWord (plus n) y)=P x y := by
  rw [P_collision,P_collision,
    show realAmp x (moveWord (plus n) y) = fun u=>shiftSign (plus n) u*realAmp x y u from
      funext (realAmp_move _ _ _)]
  unfold collision wCross
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases h:energy c4Lam u=energy c4Lam v
  · have he:even u=even v := even_determined u v h
    have hp := (abs_eq (by norm_num : (0:ℝ)≤1)).mp (even_abs v)
    simp only [h,ite_true,sign_plus,he]
    rcases hp with hv|hv <;> rw [hv] <;> ring
  · simp [h]

theorem even_relative (n:ℕ) (x y:Word n) :
    |Q (plus n) x y-P x y|≤errorFactor n*P x y := by
  have h:=Q_relative (plus n) x y
  rw [P_even,show (P x y+P x y)/2=P x y by ring] at h
  simpa using h

/-- When a cell/event does not see the residual shift after the
all-opposite symmetry, its perturbed probability converges absolutely
to its original value with the same depth-uniform error. -/
theorem invisible_shift_event (n:ℕ) (d:Fin n→Bool) (x:Word n) (A:Finset (Word n))
    (hA:∀ y, y∈A ↔ moveWord d (moveWord (plus n) y)∈A) :
    |(∑ y∈A,Q d x y)-(∑ y∈A,P x y)|≤errorFactor n := by
  have he : (∑ y∈A,P x (moveWord d y))=∑ y∈A,P x y := by
    have inv : ∀ y, moveWord (plus n) (moveWord d y)=moveWord d (moveWord (plus n) y) := by
      intro y
      funext i
      change move false (move (d i) (y i)) = move (d i) (move false (y i))
      generalize d i=b
      generalize y i=j
      cases b <;> fin_cases j <;> decide
    let f := fun y:Word n=>moveWord d (moveWord (plus n) y)
    have hf : Function.Involutive f := by
      intro y
      unfold f
      rw [inv,move_inv d,move_inv (plus n)]
    have heq : Function.Injective f := hf.injective
    calc
      _=∑ y∈A,P x (f y) := by
        apply sum_congr rfl
        intro y _
        rw [←P_even n x (moveWord d y),inv]
      _=∑ y∈A,P x y := by
        apply sum_bij (fun y _=>f y)
        · exact fun y hy=>(hA y).mp hy
        · intro y _ z _ hh
          exact heq hh
        · intro y hy
          exact ⟨f y,(hA _).mp hy,hf y⟩
        · intro y _
          rfl
  have h:=event_error d x A
  have hm:(∑ y∈A,midpoint d x y)=∑ y∈A,P x y := by
    unfold midpoint
    rw [←sum_div,sum_add_distrib,he]
    ring
  rw [hm] at h
  simpa using h

#print axioms errorFactor_zero
#print axioms midpoint_sum
#print axioms total_pointwise_error
#print axioms event_error
#print axioms P_even
#print axioms even_relative
#print axioms invisible_shift_event
end FractalSwitch
