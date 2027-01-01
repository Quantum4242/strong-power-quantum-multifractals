import FractalC4Sectors

/-! Uniform relative stability of the *actual* Cesàro probability
matrix for any single global matching, with an explicit exponential
error. A unit-phase evaluation gives a stronger base (3/4) at the
cost of an additional linear polynomial factor. -/
noncomputable section
open Classical Finset Polynomial CyclePilotMatrix FractalC4Gap FractalPhysical
open scoped Topology
set_option maxHeartbeats 500000
namespace FractalSwitch
variable {K:Type*} [Fintype K]

def phaseChoice : ℂ := ⟨1/3, Real.sqrt (8/9)⟩
lemma phaseChoice_unit : Complex.normSq phaseChoice=1 := by
  have h:=Real.sq_sqrt (by norm_num : (0:ℝ)≤8/9)
  unfold phaseChoice
  rw [Complex.normSq_apply]
  change (1/3:ℝ)*(1/3)+Real.sqrt (8/9)*Real.sqrt (8/9)=1
  nlinarith

def rowCoeff (x y:K→Fin 4) (i:K) (a:Fin 4) := localAmp (x i) (y i) a
def signedRowCoeff (x y:K→Fin 4) (i:K) (a:Fin 4) := sgn a * rowCoeff x y i a

lemma r_cases (x y:Fin 4) :
    localAmp x y 1+localAmp x y 2+localAmp x y 3=3/4 ∨
    localAmp x y 1+localAmp x y 2+localAmp x y 3= -1/4 := by
  fin_cases x <;> fin_cases y <;> norm_num [localAmp,eigenBasis4,inverseBasis4]

lemma sr_cases (x y:Fin 4) :
    sgn 1*localAmp x y 1+sgn 2*localAmp x y 2+sgn 3*localAmp x y 3= -3/4 ∨
    sgn 1*localAmp x y 1+sgn 2*localAmp x y 2+sgn 3*localAmp x y 3=1/4 := by
  fin_cases x <;> fin_cases y <;> norm_num [sgn,localAmp,eigenBasis4,inverseBasis4]

lemma a_const (x y:Fin 4): localAmp x y 0=1/4 := by
  fin_cases x <;> fin_cases y <;> norm_num [localAmp,eigenBasis4,inverseBasis4]

lemma factor_phase (r:ℝ) (hr:r=3/4∨r= -1/4) :
    (4/3:ℝ)*r^2=Complex.normSq ((r:ℂ)+((1/4:ℝ):ℂ)*phaseChoice) := by
  have hs:=Real.sq_sqrt (by norm_num:(0:ℝ)≤8/9)
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,zero_add,phaseChoice]
  rcases hr with h|h <;> rw [h] <;> nlinarith

lemma signed_factor_phase (r:ℝ) (hr:r= -3/4∨r=1/4) :
    (4/3:ℝ)*r^2=Complex.normSq ((r:ℂ)+((1/4:ℝ):ℂ)*(-phaseChoice)) := by
  have h: -r=3/4∨ -r= -1/4 := by rcases hr with h|h <;> norm_num [h]
  have hh:=factor_phase (-r) h
  rw [Complex.ofReal_neg] at hh
  rw [show -(r:ℂ)+((1/4:ℝ):ℂ)*phaseChoice = -((r:ℂ)+((1/4:ℝ):ℂ)*(-phaseChoice)) by ring,
    Complex.normSq_neg,neg_sq] at hh
  exact hh

def coeffMass (p:Polynomial ℝ) (n:ℕ) := ∑ j∈range (n+1),p.coeff j^2
def lowMass (p:Polynomial ℝ) (n:ℕ) := ∑ j∈range (n+1),if j≤1 then p.coeff j^2 else 0

lemma lowMass_bound (p:Polynomial ℝ) (n:ℕ) :
    lowMass p n≤p.coeff 0^2+p.coeff 1^2 := by
  unfold lowMass
  rw [←sum_filter]
  have hsub : (range (n+1)).filter (fun j=>j≤1) ⊆ ({0,1}:Finset ℕ) := by
    intro j hj
    have h: j≤1 := (mem_filter.mp hj).2
    simp
    omega
  have h:=sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>sq_nonneg (p.coeff j))
  simpa using h

def errorFactor (n:ℕ) := (1+(n:ℝ)^2)*((n:ℝ)+1)*(3/4:ℝ)^n

lemma poly_low_generic (b:K→Fin 4→ℝ) (z:ℂ) (hz:Complex.normSq z=1)
    (_ha:∀ i, b i 0=1/4)
    (hm:∀ i, |b i 0|≤|b i 1+b i 2+b i 3|)
    (he:∀ i, (4/3:ℝ)*(b i 1+b i 2+b i 3)^2 ≤
      Complex.normSq (((b i 1+b i 2+b i 3:ℝ):ℂ)+(b i 0:ℂ)*z)) :
    lowMass (polyOf b) (Fintype.card K) ≤
       errorFactor (Fintype.card K)*coeffMass (polyOf b) (Fintype.card K) := by
  rw [poly_linear]
  let r := fun i:K=>b i 1+b i 2+b i 3
  let a := fun i:K=>b i 0
  let p:=linPoly r a
  let n:=Fintype.card K
  change lowMass p n ≤ errorFactor n * coeffMass p n
  have h := linPoly_low r a hm z hz (4/3) (by norm_num) he
  have hp:0<(4/3:ℝ)^n := by positivity
  have hh : lowMass p n ≤
      ((1+(n:ℝ)^2)*((n:ℝ)+1)*coeffMass p n)/((4/3:ℝ)^n) := by
    apply (le_div_iff₀ hp).2
    calc
      _≤ (p.coeff 0^2+p.coeff 1^2)*(4/3:ℝ)^n :=
          mul_le_mul_of_nonneg_right (lowMass_bound _ _) hp.le
      _≤_ := by rw [mul_comm]; exact h
  refine hh.trans_eq ?_
  rw [div_eq_mul_inv,←inv_pow]
  unfold errorFactor
  rw [show (4/3:ℝ)⁻¹=3/4 by norm_num]
  ring

lemma poly_row_low (x y:K→Fin 4) :
    lowMass (polyOf (rowCoeff x y)) (Fintype.card K) ≤
       errorFactor (Fintype.card K)*coeffMass (polyOf (rowCoeff x y)) (Fintype.card K) := by
  apply poly_low_generic _ phaseChoice phaseChoice_unit (fun i=>a_const _ _)
  · intro i
    change |localAmp (x i) (y i) 0| ≤ |localAmp (x i) (y i) 1+localAmp (x i) (y i) 2+localAmp (x i) (y i) 3|
    rw [a_const]
    rcases r_cases (x i) (y i) with h|h <;> norm_num [h]
  · intro i
    change _ ≤ Complex.normSq (((_:ℝ):ℂ)+(localAmp (x i) (y i) 0:ℂ)*phaseChoice)
    rw [a_const]
    exact (factor_phase _ (r_cases (x i) (y i))).le

lemma poly_signed_row_low (x y:K→Fin 4) :
    lowMass (polyOf (signedRowCoeff x y)) (Fintype.card K) ≤
       errorFactor (Fintype.card K)*coeffMass (polyOf (signedRowCoeff x y)) (Fintype.card K) := by
  have ha (i:K) : signedRowCoeff x y i 0=1/4 := by simp [signedRowCoeff,rowCoeff,sgn,a_const]
  apply poly_low_generic _ (-phaseChoice) (by rw [Complex.normSq_neg,phaseChoice_unit]) ha
  · intro i
    rw [ha]
    exact (by
      rcases sr_cases (x i) (y i) with h|h <;>
        norm_num [signedRowCoeff,rowCoeff,h] : |(1/4:ℝ)|≤|signedRowCoeff x y i 1+signedRowCoeff x y i 2+signedRowCoeff x y i 3|)
  · intro i
    rw [ha]
    exact (signed_factor_phase _ (sr_cases (x i) (y i))).le

lemma realAmp_poly (x y:K→Fin 4) (j:ℕ) :
    gAtom (realAmp x y) j=(polyOf (rowCoeff x y)).coeff j := (polyCoeff _ _).symm

lemma signedAmp_poly (x y:K→Fin 4) (j:ℕ) :
    gAtom (fun u=>sWord u*realAmp x y u) j=(polyOf (signedRowCoeff x y)).coeff j := by
  rw [polyCoeff]
  unfold gAtom
  apply sum_congr rfl
  intro u _
  simp [signedRowCoeff,rowCoeff,sWord,realAmp,prod_mul_distrib]

lemma P_mass (x y:K→Fin 4) :
    P x y=(coeffMass (polyOf (rowCoeff x y)) (Fintype.card K)+
      coeffMass (polyOf (signedRowCoeff x y)) (Fintype.card K))/2 := by
  rw [P_collision,split_energy]
  simp_rw [realAmp_poly,signedAmp_poly,coeffMass]

lemma Plo_mass (x y:K→Fin 4) :
    Plo x y=(lowMass (polyOf (rowCoeff x y)) (Fintype.card K)+
      lowMass (polyOf (signedRowCoeff x y)) (Fintype.card K))/2 := by
  rw [Plo,split_energy]
  simp_rw [gAtom_low,gAtom_low_sign,realAmp_poly,signedAmp_poly,lowMass]
  congr 2 <;> (apply sum_congr rfl; intro j _; split <;> simp)

theorem Plo_relative (x y:K→Fin 4) :
    Plo x y≤errorFactor (Fintype.card K)*P x y := by
  rw [Plo_mass,P_mass,←mul_div_assoc,mul_add]
  exact div_le_div_of_nonneg_right
    (add_le_add (poly_row_low x y) (poly_signed_row_low x y)) (by norm_num)

theorem Q_relative (d:K→Bool) (x y:K→Fin 4) :
    |Q d x y-(P x y+P x (moveWord d y))/2|≤
      errorFactor (Fintype.card K)*((P x y+P x (moveWord d y))/2) := by
  refine (physical_pointwise_low_error d x y).trans ?_
  rw [←mul_div_assoc,mul_add]
  exact div_le_div_of_nonneg_right
    (add_le_add (Plo_relative x y) (Plo_relative x (moveWord d y))) (by norm_num)

#print axioms factor_phase
#print axioms poly_low_generic
#print axioms P_mass
#print axioms Plo_mass
#print axioms Plo_relative
#print axioms Q_relative
end FractalSwitch
