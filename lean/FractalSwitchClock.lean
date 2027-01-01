import FractalQuarter

noncomputable section
open Finset Filter CyclePilotMatrix FractalPhysical FractalCesaro FractalSignedLattice
open FractalLatticeMoment FractalC4Limit
open scoped ComplexConjugate Topology
namespace FractalSwitch
variable {n : ℕ} {t : ℝ}

def probAt {K : Type*} [Fintype K] [DecidableEq K]
    (d : K → Bool) (t : ℝ) (x y : K → Fin 4) :=
  Complex.normSq (amplitude (newEnergy d) (ampCoeff basis4 x y) t)

open Classical in
def quantum {K : Type*} [Fintype K] (d : K → Bool) (t : ℝ) (x y : K → Fin 4) :=
  Complex.normSq (evolution (coupled d) t x y)

theorem physical_prob (d : Fin n → Bool) (t : ℝ) (x y : Word n) :
    quantum d t x y = probAt d t x y := by
  unfold quantum
  rw [coupled_amplitude]
  unfold amplitude
  have hD : @Pi.instFintype (Fin n) (fun _ => Fin 4) (fun i j => Classical.propDecidable (i=j))
      (Fin.fintype n) (fun _ => inferInstance) = (inferInstance : Fintype (Word n)) :=
    Subsingleton.elim _ _
  rw [hD]
  rfl

def localRead (f : Fin 4 → ℝ) (x y : Fin 4) :=
  ∑ i, eigenBasis4 x i * inverseBasis4 i y * (f i:ℂ)

lemma factor_sum (f : Fin 4 → ℝ) (x y : Word n) (c : ℂ) :
    (∑ u : Word n, ampCoeff basis4 x y u * (c * ((∏ i,f (u i):ℝ):ℂ))) =
      c * ∏ i, localRead f (x i) (y i) := by
  unfold localRead
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib,Complex.ofReal_prod]
  change (∏ i, eigenBasis4 (x i) (u i) * inverseBasis4 (u i) (y i)) * _ = _
  ring

lemma digit_flat (x y : Fin 4) :
    Complex.normSq (localRead delta x y) = 1/4 ∧
    Complex.normSq (localRead (fun i => delta i * sign i) x y) = 1/4 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [localRead,delta,sign,eigenBasis4,inverseBasis4,Fin.sum_univ_succ,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im]

theorem plus_flat (ht : Clock t) (x y : Word n) :
    quantum (plus n) t x y = (1/4:ℝ)^n := by
  rw [physical_prob]
  unfold probAt amplitude
  simp_rw [plus_phase ht]
  by_cases h : (-1:ℝ)^n = 1
  · simp only [ite_eq_left h,D,even,←Finset.prod_mul_distrib]
    rw [factor_sum (fun i => delta i*sign i),map_mul,map_mul,ph_sq,ph_sq,map_prod]
    simp [fun x y => (digit_flat x y).2]
  · simp only [ite_eq_right h,D]
    rw [factor_sum delta,map_mul,ph_sq,map_prod]
    simp [fun x y => (digit_flat x y).1]

def sel (e : ℝ) (u : Word (n+1)) := if flip (u 0) = e then 1 else (0:ℝ)
lemma minus_phase (ht : Clock t) (u : Word (n+1)) :
    phase (newEnergy (minus n) u) t =
      phase (-1) t * (D u:ℂ) * (sel (-((-1:ℝ)^(n+1))) u:ℂ) +
      phase (-1) t * ((-1:ℂ)^(n+1) * phase 2 t) * ((D u*even u:ℝ):ℂ) *
        (sel ((-1:ℝ)^(n+1)) u:ℂ) := by
  rw [newEnergy,sign_minus]
  change phase (q u-1+even u*flip (u 0)) t = _
  rw [reduced_phase ht]
  have hf : flip (u 0) = 1 ∨ flip (u 0) = -1 := by
    generalize u 0 = j; fin_cases j <;> norm_num [flip]
  have hh : phase 0 t = 1 := by simp [phase]
  have hm : phase (2 * -even u) t = ((-even u:ℝ):ℂ) * phase 2 t :=
    signed_two ht _ (by rw [abs_neg,even_abs])
  have hm2 : phase (-(2 * even u)) t = -(even u:ℂ) * phase 2 t := by simpa using hm
  unfold sel
  have hc : (((-1:ℝ)^(n+1):ℝ):ℂ) = (-1:ℂ)^(n+1) := by norm_cast
  rw [←hc]
  rcases neg_one_pow_eq_or ℝ (n+1) with h|h <;> rcases hf with h'|h' <;>
    rw [h,h'] <;> norm_num [hh,←two_mul,signed_two ht _ (even_abs _),hm,hm2] <;> ring

#print axioms physical_prob
#print axioms factor_sum
#print axioms digit_flat
#print axioms plus_flat
#print axioms minus_phase
end FractalSwitch
