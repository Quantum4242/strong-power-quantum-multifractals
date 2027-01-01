import FractalSwitchPointwise

/-! Signed projector amplitudes connect the universal low-collision
inequality directly to every physical row of the matching switch. -/
noncomputable section
open Classical Finset Filter CyclePilotMatrix FractalC4Gap FractalPhysical FractalCesaro FractalProduct
open scoped ComplexConjugate Topology
set_option maxHeartbeats 500000
namespace FractalSwitch
variable {K : Type*} [Fintype K]

def localAmp (x y a : Fin 4) : ℝ :=
  (eigenBasis4 x a * inverseBasis4 a y).re

lemma localAmp_real (x y a : Fin 4) :
    ((localAmp x y a : ℝ) : ℂ) = eigenBasis4 x a * inverseBasis4 a y := by
  fin_cases x <;> fin_cases y <;> fin_cases a <;>
    norm_num [localAmp,eigenBasis4,inverseBasis4]

def realAmp (x y u : K→Fin 4) : ℝ := ∏ i,localAmp (x i) (y i) (u i)

lemma realAmp_cast (x y u : K→Fin 4) :
    ((realAmp x y u:ℝ):ℂ) = ampCoeff basis4 x y u := by
  unfold realAmp ampCoeff
  rw [Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  exact localAmp_real _ _ _

lemma localAmp_move (d:Bool) (x y a:Fin 4) :
    localAmp x (move d y) a = eig d a * localAmp x y a := by
  cases d <;> fin_cases x <;> fin_cases y <;> fin_cases a <;>
    norm_num [localAmp,eigenBasis4,inverseBasis4,move,eig,sign,flip]

lemma realAmp_move (d:K→Bool) (x y u:K→Fin 4) :
    realAmp x (moveWord d y) u = shiftSign d u * realAmp x y u := by
  unfold realAmp shiftSign moveWord
  simp_rw [localAmp_move,prod_mul_distrib]

lemma shiftSign_pm (d:K→Bool) (u:K→Fin 4) :
    shiftSign d u=1 ∨ shiftSign d u= -1 := by
  have h (i:K) : |eig (d i) (u i)|=1 := by
    generalize d i=b
    generalize u i=a
    cases b <;> fin_cases a <;> norm_num [eig,sign,flip]
  apply (abs_eq (by norm_num : (0:ℝ)≤1)).mp
  simp [shiftSign,abs_prod,h]

lemma P_collision (x y:K→Fin 4) :
    P x y = collision (energy c4Lam) (realAmp x y) := by
  have h := FractalPhysical.actual_strong_cesaro base basis4 c4Lam square_basis x y
  have h' := Complex.continuous_re.continuousAt.tendsto.comp h
  have h'' : Tendsto (cm (fun t=>oldProb t x y)) atTop
      (𝓝 ((dephased c4Lam basis4 x y).re)) := by
    simpa only [Function.comp_def,cm_re,oldProb] using h'
  rw [tendsto_nhds_unique (P_limit x y) h'']
  unfold dephased collision wCross
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro u _
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro v _
  rw [←realAmp_cast,←realAmp_cast]
  split <;> simp_all

lemma Q_collision (d:K→Bool) (x y:K→Fin 4) :
    Q d x y = collision (newEnergy d) (realAmp x y) := by
  unfold Q collision wCross
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro u _
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro v _
  rw [coeff,←realAmp_cast,←realAmp_cast]
  split <;> simp_all

def Plo (x y:K→Fin 4) := collision (energy c4Lam) (low (energy c4Lam) (realAmp x y))

theorem physical_pointwise_low_error (d:K→Bool) (x y:K→Fin 4) :
    |Q d x y-(P x y+P x (moveWord d y))/2|≤
      (Plo x y+Plo x (moveWord d y))/2 := by
  rw [P_collision,P_collision,Q_collision,Plo,Plo]
  have hm : realAmp x (moveWord d y) = fun u=>shiftSign d u*realAmp x y u := funext (realAmp_move d x y)
  rw [hm]
  have h (u:K→Fin 4) :
      low (energy c4Lam) (fun u=>shiftSign d u*realAmp x y u) u =
      shiftSign d u*low (energy c4Lam) (realAmp x y) u := by
    unfold low
    split <;> simp_all
  rw [funext h]
  unfold newEnergy
  apply collision_low_error _ _ _ (shiftSign_pm d)
  intro u v huv
  simpa [energy] using c4_normalized_gap u v 1 one_pos (by simpa [energy] using huv)

#print axioms realAmp_cast
#print axioms realAmp_move
#print axioms P_collision
#print axioms Q_collision
#print axioms physical_pointwise_low_error
end FractalSwitch
