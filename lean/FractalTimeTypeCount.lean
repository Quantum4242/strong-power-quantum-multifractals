import FractalTimeEmpiricalActual
import FractalEntropyFinite
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-! Exact multinomial type cardinality by the existing orbit-stabilizer
and permutation-fiber theorem, with a uniform logarithmic Stirling error. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter Real
open scoped BigOperators Topology
namespace FractalTimeGrouping
open FractalEmpirical FractalTypes FractalEntropyFinite
variable {V:Type*} [Fintype V] [DecidableEq V]

lemma histogram_fiber_card {n:ℕ} (w:Fin n→V) (v:V):
    Fintype.card {i // w i=v}=(histogram w v).val := by
  rw [Fintype.card_subtype]
  rfl

lemma histogram_perm {n:ℕ} (w:Fin n→V) (e:Equiv.Perm (Fin n)):
    histogram (w∘e)=histogram w := by
  funext v
  apply Fin.ext
  rw [←histogram_fiber_card,←histogram_fiber_card]
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _=>Iff.rfl))

lemma histogram_exists_perm {n:ℕ} (w z:Fin n→V) (h:histogram z=histogram w):
    ∃ e:Equiv.Perm (Fin n),w∘e=z := by
  have hcards (v:V): Fintype.card {i // z i=v}=Fintype.card {i // w i=v} := by
    rw [histogram_fiber_card,histogram_fiber_card,h]
  let e:=Equiv.ofFiberEquiv (f:=z) (g:=w) (fun v=>Fintype.equivOfCardEq (hcards v))
  exact ⟨e,funext (fun i=>Equiv.ofFiberEquiv_map _ i)⟩

theorem type_card_factorial {n:ℕ} (w:Fin n→V) :
    typeSize (histogram w)*(∏ v,(histogram w v).val.factorial)=n.factorial := by
  let G := DomMulAct (Equiv.Perm (Fin n))
  letI : Fintype G := Fintype.ofEquiv (Equiv.Perm (Fin n)) DomMulAct.mk
  letI : Fintype (MulAction.orbit G w) := Fintype.ofFinite _
  letI : Fintype (MulAction.stabilizer G w) := Fintype.ofFinite _
  have horbit (z:Fin n→V) : z∈MulAction.orbit G w ↔ histogram z=histogram w := by
    constructor
    · rintro ⟨g,rfl⟩
      exact histogram_perm w (DomMulAct.mk.symm g)
    · intro h
      obtain ⟨e,he⟩:=histogram_exists_perm w z h
      exact ⟨DomMulAct.mk e,he⟩
  have ho : Fintype.card (MulAction.orbit G w)=typeSize (histogram w) := by
    have hh := Fintype.card_congr (Equiv.subtypeEquivRight horbit)
    rw [hh,Fintype.card_subtype]
    rfl
  have hstab : Fintype.card (MulAction.stabilizer G w) =
      ∏ v,(histogram w v).val.factorial := by
    have he : (MulAction.stabilizer G w) ≃ {g:Equiv.Perm (Fin n)//w∘g=w}:=
      Equiv.subtypeEquiv DomMulAct.mk.symm (fun g=>DomMulAct.mem_stabilizer_iff)
    rw [Fintype.card_congr he,DomMulAct.stabilizer_card]
    simp_rw [histogram_fiber_card]
  have hG : Fintype.card G=n.factorial := by
    rw [Fintype.card_congr (DomMulAct.mk.symm : G≃Equiv.Perm (Fin n)),Fintype.card_perm,Fintype.card_fin]
  have h:=MulAction.card_orbit_mul_card_stabilizer_eq_card_group G w
  rwa [ho,hstab,hG] at h

lemma factorial_log_error (n:ℕ) :
    |log (n.factorial:ℝ)-((n:ℝ)*log n-n)|≤log (n+1)+1 := by
  by_cases hn:n=0
  · subst n; norm_num
  · have hN:(1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hlog:=Real.le_sum_log_nat n
    rw [Real.sum_log_eq_log_factorial] at hlog
    have hup:=Real.sum_log_le hN
    rw [Nat.floor_natCast,Real.sum_log_eq_log_factorial] at hup
    have hl : log (n:ℝ)≤log ((n:ℝ)+1):=Real.log_le_log (by positivity) (by linarith)
    rw [abs_le]
    constructor <;> linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ)≤n+1)]

#print axioms histogram_exists_perm
#print axioms type_card_factorial
#print axioms factorial_log_error
end FractalTimeGrouping
