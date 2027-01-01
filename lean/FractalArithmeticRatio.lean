import FractalTimeGrouping
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
open Finset Classical
open scoped BigOperators
namespace FractalArithmetic
open FractalTypes
theorem field_histogram {F V:Type*} [CommGroupWithZero F] [Fintype V] [DecidableEq V]
    (α:V→F) (n:ℕ) (w:Fin n→V) :
    (∏ i,α (w i))=∏ j,α j^(histogram w j).val := by
  unfold histogram
  rw [←Finset.prod_fiberwise' univ w α]
  simp only [prod_const]

def exponentDiff {V:Type*} [Fintype V] [DecidableEq V] {n:ℕ} (w v:Fin n→V) (i:V):ℤ :=
  (histogram w i).val-(histogram v i).val

theorem exponentDiff_bound {V:Type*} [Fintype V] [DecidableEq V] {n:ℕ}
    (w v:Fin n→V) (i:V): |(exponentDiff w v i:ℝ)|≤n := by
  have h1:(histogram w i).val ≤ n := Nat.le_of_lt_succ (histogram w i).isLt
  have h2:(histogram v i).val ≤ n := Nat.le_of_lt_succ (histogram v i).isLt
  unfold exponentDiff
  push_cast
  rw [abs_le]
  have hw : ((histogram w i).val:ℝ)≤n:=by exact_mod_cast h1
  have hv : ((histogram v i).val:ℝ)≤n:=by exact_mod_cast h2
  have hw0 : 0≤((histogram w i).val:ℝ):=by positivity
  have hv0 : 0≤((histogram v i).val:ℝ):=by positivity
  constructor <;> linarith

theorem field_product_ratio {F V:Type*} [Field F] [Fintype V] [DecidableEq V]
    (α:V→F) (hα:∀ i,α i≠0) {n:ℕ} (w v:Fin n→V) :
    (∏ i,α (w i))/(∏ i,α (v i))=∏ j,α j^exponentDiff w v j := by
  rw [field_histogram α n w,field_histogram α n v,←Finset.prod_div_distrib]
  apply prod_congr rfl
  intro j hj
  unfold exponentDiff
  rw [zpow_sub₀ (hα j)]
  simp

theorem ratio_to_gap (γ x y:ℝ) (hx: x≠0) (hy:y≠0)
    (hxy:γ≤|x/y-1|) (hyx:γ≤|y/x-1|):
    γ*max |x| |y|≤|x-y| := by
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h]
    have hh:=mul_le_mul_of_nonneg_right hxy (abs_nonneg y)
    rw [show x/y-1=(x-y)/y by field_simp,abs_div,div_mul_cancel₀ _ (abs_ne_zero.mpr hy)] at hh
    exact hh
  · rw [max_eq_left h]
    have hh:=mul_le_mul_of_nonneg_right hyx (abs_nonneg x)
    rw [show y/x-1=(y-x)/x by field_simp,abs_div,div_mul_cancel₀ _ (abs_ne_zero.mpr hx),abs_sub_comm] at hh
    exact hh

#print axioms exponentDiff_bound
#print axioms field_product_ratio
#print axioms ratio_to_gap
end FractalArithmetic
