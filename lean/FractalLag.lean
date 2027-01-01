import FractalSwitchClock

noncomputable section
open Finset Filter CyclePilotMatrix FractalPhysical FractalCesaro FractalCharacteristicPeak
open FractalC4Gap Real
open scoped ComplexConjugate Topology
namespace FractalSwitch
variable {n : ℕ} {t : ℝ}

def digit (y u : Fin 4) : ℂ := eigenBasis4 0 u * inverseBasis4 u y
def twist (d : Bool) (u : Fin 4) := if d then 3-u else u
def test (d : Bool) (y : Fin 4) : ℝ := if d then flip y else 1
def lag (j : Fin n) (u : Word n) : Word n := fun i => twist (decide (i=j)) (u i)

lemma digit_ortho (d : Bool) (u v : Fin 4) :
    (∑ y, (test d y : ℂ) * (digit y u * conj (digit y v))) =
      if twist d u = v then 1/4 else 0 := by
  cases d <;> fin_cases u <;> fin_cases v <;>
    norm_num [test,flip,twist,digit,eigenBasis4,inverseBasis4,Fin.sum_univ_succ,map_div₀,map_ofNat]

theorem lag_ortho (j : Fin n) (u v : Word n) :
    (∑ y : Word n, (flip (y j):ℂ) * coeff (ampCoeff basis4 0 y) u v) =
      if lag j u = v then (1/4:ℂ)^n else 0 := by
  let h := fun (i : Fin n) (y : Fin 4) =>
    (test (decide (i=j)) y:ℂ) * (digit y (u i) * conj (digit y (v i)))
  have he (y : Word n) : (flip (y j) : ℂ) * coeff (ampCoeff basis4 0 y) u v =
      ∏ i, h i (y i) := by
    simp only [h,prod_mul_distrib,←map_prod,coeff]
    have hh : ∏ i, (test (decide (i=j)) (y i):ℂ) = (flip (y j):ℂ) := by
      rw [prod_eq_single j]
      · simp [test]
      · intro i _ hi; simp [test,hi]
      · simp
    rw [hh]
    rfl
  simp_rw [he]
  rw [←Fintype.prod_sum h]
  unfold h
  simp_rw [digit_ortho]
  by_cases hh : lag j u = v
  · subst v
    simp [lag]
  · rw [ite_eq_right hh]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def bias (j : Fin n) (d : Fin n → Bool) (t : ℝ) :=
  ∑ y : Word n, flip (y j) * quantum d t 0 y

theorem lag_formula (j : Fin n) (d : Fin n → Bool) (t : ℝ) :
    bias j d t = (1/4:ℝ)^n * ∑ u : Word n,
      cos ((newEnergy d u - newEnergy d (lag j u))*t) := by
  have hc : (bias j d t : ℂ) = (1/4:ℂ)^n * ∑ u : Word n,
      phase (newEnergy d u - newEnergy d (lag j u)) t := by
    unfold bias
    simp only [physical_prob,probAt,Complex.ofReal_sum,Complex.ofReal_mul,amplitude_sq,
      mul_sum,←mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    simp_rw [←Finset.sum_mul,lag_ortho,ite_mul,zero_mul]
    simp
  have hh := congrArg Complex.re hc
  rw [Complex.ofReal_re,show (1/4:ℂ)^n = (((1/4:ℝ)^n:ℝ):ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul,Complex.re_sum] at hh
  simpa only [phase_real] using hh

#print axioms digit_ortho
#print axioms lag_ortho
#print axioms lag_formula
end FractalSwitch
