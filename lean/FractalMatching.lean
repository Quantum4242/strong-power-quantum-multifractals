import FractalSwitchReturn

noncomputable section
open Classical Finset Filter CyclePilotMatrix FractalProduct FractalPhysical
open FractalC4Gap FractalCesaro FractalLatticeMoment FractalC4Limit
open scoped Topology ComplexConjugate
namespace FractalSwitch

/-- In cyclic vertex order, the binary Gray labels are 00,01,11,10. -/
def move (d : Bool) (x : Fin 4) := if d then 1-x else x+2
def eig (d : Bool) (i : Fin 4) := sign i * (if d then flip i else 1)

lemma local_eigen (d : Bool) (x i : Fin 4) :
    eigenBasis4 (move d x) i = eigenBasis4 x i * (eig d i : ℂ) := by
  cases d <;> fin_cases x <;> fin_cases i <;>
    norm_num [move,eig,sign,flip,eigenBasis4]

lemma square_basis :
    1+cycle4Adj = (basis4 : Matrix (Fin 4) (Fin 4) ℂ) *
      Matrix.diagonal (fun i => (c4Lam i : ℂ)) * (↑basis4⁻¹ : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h : Matrix.diagonal (fun i => (c4Lam i : ℂ)) = 1 + Matrix.diagonal eigenvalue4 := by
    rw [←Matrix.diagonal_one,Matrix.diagonal_add]
    congr 1
    funext i; fin_cases i <;> norm_num [c4Lam,eigenvalue4]
  rw [h,mul_add,add_mul,mul_one,Units.mul_inv,spectrum4]

variable {K : Type*} [Fintype K]

def moveWord (d : K → Bool) (x : K → Fin 4) := fun i => move (d i) (x i)
def matching (d : K → Bool) : Matrix (K → Fin 4) (K → Fin 4) ℂ :=
  fun x y => if moveWord d x = y then 1 else 0
def coupled (d : K → Bool) := strongAdj (1+cycle4Adj) + matching d
def shiftSign (d : K → Bool) (u : K → Fin 4) := ∏ i, eig (d i) (u i)
def newEnergy (d : K → Bool) (u : K → Fin 4) := energy c4Lam u - 1 + shiftSign d u

theorem coupled_diag (d : K → Bool) :
    coupled d = (↑(tensorUnits (K:=K) basis4) : Matrix (K → Fin 4) (K → Fin 4) ℂ) *
      Matrix.diagonal (fun u => (newEnergy d u:ℂ)) *
      (↑(tensorUnits (K:=K) basis4)⁻¹ : Matrix (K → Fin 4) (K → Fin 4) ℂ) := by
  let U := tensorUnits (K:=K) basis4
  have hh : matching d * (U : Matrix _ _ ℂ) =
      (U : Matrix _ _ ℂ) * Matrix.diagonal (fun u => (shiftSign d u:ℂ)) := by
    ext x u
    rw [Matrix.mul_diagonal,Matrix.mul_apply]
    simp only [matching,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true]
    change (∏ i,eigenBasis4 (move (d i) (x i)) (u i)) =
      (∏ i,eigenBasis4 (x i) (u i)) * ((∏ i,eig (d i) (u i) : ℝ):ℂ)
    simp_rw [local_eigen,prod_mul_distrib,Complex.ofReal_prod]
  have hm : matching d = (U : Matrix _ _ ℂ) * Matrix.diagonal (fun u => (shiftSign d u:ℂ)) *
      (↑U⁻¹ : Matrix _ _ ℂ) := by rw [←hh,mul_assoc,Units.mul_inv,mul_one]
  rw [coupled,hm,strong_diagonalized _ basis4 _ square_basis]
  unfold U
  rw [←add_mul,←mul_add,Matrix.diagonal_add]
  simp [newEnergy,energy]

theorem coupled_amplitude (d : K → Bool) (t : ℝ) (x y : K → Fin 4) :
    evolution (coupled d) t x y = amplitude (newEnergy d) (ampCoeff basis4 x y) t := by
  rw [evolution_entry _ _ _ (coupled_diag d)]
  apply sum_congr rfl
  intro u _
  unfold phase ampCoeff
  rw [prod_mul_distrib]
  change (∏ i,eigenBasis4 (x i) (u i)) * _ * (∏ i,inverseBasis4 (u i) (y i)) =
    ((∏ i,eigenBasis4 (x i) (u i)) * (∏ i,inverseBasis4 (u i) (y i))) * _
  rw [show Complex.I * (t:ℂ) * (newEnergy d u:ℂ) =
    Complex.I * (newEnergy d u:ℂ) * (t:ℂ) by ring]
  ring

def observed (d : K → Bool) (x : K → Fin 4) (T : ℝ) :=
  avg (fun t => (Complex.normSq (evolution (coupled d) t x x):ℂ)) T

theorem observed_limit (d : K → Bool) (x : K → Fin 4) :
    Tendsto (observed d x) atTop (𝓝 (∑ u, ∑ v,
      if newEnergy d u = newEnergy d v then coeff (ampCoeff basis4 x x) u v else 0)) := by
  unfold observed
  simp_rw [coupled_amplitude]
  exact cesaro_limit _ _

variable {n : ℕ}

def plus (n : ℕ) : Fin n → Bool := fun _ => false
def minus (n : ℕ) : Fin (n+1) → Bool := fun i => decide (i = 0)

lemma sign_plus (u : Word n) : shiftSign (plus n) u = even u := by
  simp [shiftSign,even,eig,plus]
lemma sign_minus (u : Word (n+1)) : shiftSign (minus n) u = odd u := by
  simp [shiftSign,odd,even,eig,minus,Fin.prod_univ_succ,mul_assoc,mul_comm]

theorem physical_shift (d : Fin n → Bool) (s : Word n → ℝ) (hs : shiftSign d = s)
    (x : Word n) : Tendsto (observed d x) atTop (𝓝 (ret s : ℂ)) := by
  have hl := observed_limit d x
  have hD : @Pi.instFintype (Fin n) (fun _ => Fin 4) (fun i j => Classical.propDecidable (i=j))
      (Fin.fintype n) (fun _ => inferInstance) = (inferInstance : Fintype (Word n)) :=
    Subsingleton.elim _ _
  rw [hD] at hl
  unfold ret pair
  simp only [Complex.ofReal_sum]
  have he : (∑ u, ∑ v, if newEnergy d u = newEnergy d v then coeff (ampCoeff basis4 x x) u v else 0) =
      ∑ u, ∑ v, ((if shifted s u = shifted s v then w u*w v else 0:ℝ):ℂ) := by
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    have hnew : newEnergy d = shifted s := by funext z; rw [newEnergy,hs]; rfl
    rw [hnew]
    by_cases h : shifted s u = shifted s v
    · rw [ite_eq_left h,ite_eq_left h,coeff,FractalSignedLattice.c4_ampCoeff_return,FractalSignedLattice.c4_ampCoeff_return,Complex.conj_ofReal,Complex.ofReal_mul]; rfl
    · rw [ite_eq_right h,ite_eq_right h,Complex.ofReal_zero]
  rw [he] at hl
  exact hl

theorem plus_actual (x : Word n) :
    Tendsto (observed (plus n) x) atTop (𝓝 (ret (even (n:=n)) : ℂ)) :=
  physical_shift _ _ (funext sign_plus) x

theorem minus_actual (x : Word (n+1)) :
    Tendsto (observed (minus n) x) atTop (𝓝 (ret (odd (n:=n)) : ℂ)) :=
  physical_shift _ _ (funext sign_minus) x

#print axioms square_basis
#print axioms coupled_diag
#print axioms coupled_amplitude
#print axioms observed_limit
#print axioms plus_actual
#print axioms minus_actual
end FractalSwitch
