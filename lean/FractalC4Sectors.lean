import FractalPolynomialBound

/-! Exact signed coefficient groups for all physical C4 strong-power
matrix entries. This uses ordinary generating polynomials, not a
numerically constructed multifractal. -/
noncomputable section
open Classical Finset Polynomial CyclePilotMatrix FractalC4Gap FractalPhysical
open scoped ComplexConjugate
set_option maxHeartbeats 500000
namespace FractalSwitch
variable {K:Type*} [Fintype K]

def slotDegree (j:Fin 4) : ℕ := if j=0 then 1 else 0
def sgn (j:Fin 4) : ℝ := if j=3 then -1 else 1
def deg (u:K→Fin 4) := ∑ i,slotDegree (u i)
def sWord (u:K→Fin 4) := ∏ i,sgn (u i)

lemma deg_le (u:K→Fin 4) : deg u≤Fintype.card K := by
  unfold deg
  calc
    _≤∑ _:K,1:=sum_le_sum fun i _=>by unfold slotDegree; split <;> omega
    _=_:=by simp

lemma sWord_pm (u:K→Fin 4) : sWord u=1∨sWord u= -1 := by
  apply (abs_eq (by norm_num : (0:ℝ)≤1)).mp
  have h (j:Fin 4) : |sgn j|=1 := by fin_cases j <;> norm_num [sgn]
  simp [sWord,abs_prod,h]

lemma energy_degree (u:K→Fin 4) :
    energy c4Lam u=sWord u*(3:ℝ)^deg u := by
  unfold energy sWord deg
  rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  generalize u i=j
  fin_cases j <;> norm_num [c4Lam,sgn,slotDegree]

lemma abs_energy_degree (u:K→Fin 4) :
    |energy c4Lam u|=(3:ℝ)^deg u := by
  rw [energy_degree,abs_mul,abs_of_pos (show 0<(3:ℝ)^deg u by positivity)]
  rcases sWord_pm u with h|h <;> simp [h]

lemma energy_eq_iff (u v:K→Fin 4) :
    energy c4Lam u=energy c4Lam v ↔ deg u=deg v ∧ sWord u=sWord v := by
  constructor
  · intro h
    have h' := congrArg abs h
    rw [abs_energy_degree,abs_energy_degree] at h'
    have hd := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<3)).injective h'
    refine ⟨hd,?_⟩
    rw [energy_degree,energy_degree,hd] at h
    exact mul_right_cancel₀ (by positivity : (3:ℝ)^deg v≠0) h
  · rintro ⟨h,s⟩
    rw [energy_degree,energy_degree,h,s]

lemma low_degree (u:K→Fin 4) : |energy c4Lam u|≤3 ↔ deg u≤1 := by
  rw [abs_energy_degree]
  simpa only [pow_one] using ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<3)).le_iff_le (a:=deg u) (b:=1))

def gAtom (b:(K→Fin 4)→ℝ) (j:ℕ) := ∑ u,if deg u=j then b u else 0

lemma collision_degree (b:(K→Fin 4)→ℝ) :
    collision (fun u=>(deg u:ℝ)) b = ∑ j∈range (Fintype.card K+1),gAtom b j^2 := by
  unfold collision wCross gAtom
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s:=range _)]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (deg u)]
  · by_cases h:deg u=deg v
    · simp [h]
    · simp [h,Ne.symm h]
  · intro j hj hj'
    simp [Ne.symm hj']
  · intro ha
    exact (ha (mem_range.mpr (by have := deg_le u; omega))).elim

lemma split_energy (b:(K→Fin 4)→ℝ) :
    collision (energy c4Lam) b =
      ((∑ j∈range (Fintype.card K+1),gAtom b j^2)+
       ∑ j∈range (Fintype.card K+1),gAtom (fun u=>sWord u*b u) j^2)/2 := by
  rw [←collision_degree,←collision_degree,←collision_split _ _ _ sWord_pm]
  unfold collision wCross
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro v _
  simp only [energy_eq_iff,Nat.cast_inj]
  by_cases h:deg u=deg v
  · rcases sWord_pm u with hu|hu <;> rcases sWord_pm v with hv|hv <;> norm_num [h,hu,hv,part]
  · simp [h]

lemma gAtom_low (b:(K→Fin 4)→ℝ) (j:ℕ) :
    gAtom (low (energy c4Lam) b) j = if j≤1 then gAtom b j else 0 := by
  unfold gAtom low
  simp_rw [low_degree]
  by_cases hj:j≤1
  · rw [ite_eq_left hj]
    apply sum_congr rfl
    intro u _
    by_cases h:deg u=j <;> simp [h,hj]
  · rw [ite_eq_right hj]
    apply sum_eq_zero
    intro u _
    by_cases h:deg u=j <;> simp [h,hj]

lemma gAtom_low_sign (b:(K→Fin 4)→ℝ) (j:ℕ) :
    gAtom (fun u=>sWord u*low (energy c4Lam) b u) j =
      if j≤1 then gAtom (fun u=>sWord u*b u) j else 0 := by
  rw [←gAtom_low]
  unfold gAtom low
  apply sum_congr rfl
  intro u _
  by_cases h:deg u=j <;> by_cases hh:|energy c4Lam u|≤3 <;> simp [h,hh]

def polyOf (b:K→Fin 4→ℝ) : Polynomial ℝ :=
    ∏ i,∑ j:Fin 4,monomial (slotDegree j) (b i j)

lemma mono_prod (b:K→Fin 4→ℝ) (u:K→Fin 4) :
    (∏ i,monomial (slotDegree (u i)) (b i (u i))) =
      monomial (deg u) (∏ i,b i (u i)) := by
  unfold deg
  have h (A:Finset K):
      (∏ i∈A,monomial (slotDegree (u i)) (b i (u i))) =
      monomial (∑ i∈A,slotDegree (u i)) (∏ i∈A,b i (u i)) := by
    induction A using Finset.induction_on with
    | empty => simp [Polynomial.monomial_zero_left]
    | insert i A hi ih =>
      rw [prod_insert hi,ih,monomial_mul_monomial,sum_insert hi,prod_insert hi]
  exact h univ

lemma polyCoeff (b:K→Fin 4→ℝ) (j:ℕ) :
    (polyOf b).coeff j=gAtom (fun u=>∏ i,b i (u i)) j := by
  unfold polyOf
  rw [Fintype.prod_sum]
  simp_rw [mono_prod,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial_apply]
  rfl

lemma poly_linear (b:K→Fin 4→ℝ) :
    polyOf b=linPoly (fun i=>b i 1+b i 2+b i 3) (fun i=>b i 0) := by
  unfold polyOf linPoly
  apply prod_congr rfl
  intro i _
  rw [Fin.sum_univ_four]
  simp only [slotDegree,show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,
    show (3:Fin 4)≠0 by decide,ite_true,ite_false,←C_mul_X_pow_eq_monomial,pow_zero,pow_one,mul_one,map_add]
  ring

#print axioms energy_degree
#print axioms energy_eq_iff
#print axioms split_energy
#print axioms gAtom_low
#print axioms polyCoeff
#print axioms poly_linear
end FractalSwitch
