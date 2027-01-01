import FractalFisherC5Arithmetic
import FractalPhysical

/-! Exact shifted adjacency eigensystem of the ordinary five-cycle. -/
noncomputable section
open Real Finset Matrix Classical
open scoped BigOperators
namespace FractalFisher

def s5 : ℝ := sin (2*π/5)
def t5 : ℝ := sin (4*π/5)
def c5S : Fin 5 → ℝ := ![0,s5,t5,-t5,-s5]
def c5T : Fin 5 → ℝ := ![0,t5,-s5,s5,-t5]

lemma s5_sq : s5^2+a5^2=1 := by
  unfold s5; rw [←cos_two_fifths]; exact sin_sq_add_cos_sq _
lemma t5_sq : t5^2+b5^2=1 := by
  unfold t5; rw [←cos_four_fifths]; exact sin_sq_add_cos_sq _
lemma s5_t5 : t5=2*a5*s5 := by
  rw [t5,show 4*π/5=2*(2*π/5) by ring,sin_two_mul,cos_two_fifths,s5]
  ring
lemma s5_linear1 : s5+t5=c5Phi*s5 := by
  rw [s5_t5]
  unfold a5 c5Phi
  ring
lemma s5_linear2 : t5-s5=c5Psi*t5 := by
  rw [s5_t5]
  unfold c5Psi a5
  linear_combination (s5/4) * Real.sq_sqrt (by norm_num:(0:ℝ)≤5)

def c5Shift : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1,1,0,0,1;1,1,1,0,0;0,1,1,1,0;0,0,1,1,1;1,0,0,1,1]

def c5BasisRaw : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => (![1,c5A i,c5B i,c5S i,c5T i]:Fin 5→ℝ) j

def c5InvRaw : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => ((if i=0 then 1/5 else 2/5):ℂ)* c5BasisRaw j i

set_option maxHeartbeats 1800000 in
lemma c5_basis_left : c5BasisRaw*c5InvRaw=1 := by
  ext i j
  apply Complex.ext
  all_goals
    fin_cases i <;> fin_cases j <;>
      norm_num [c5BasisRaw,c5InvRaw,c5A,c5B,c5S,c5T, Matrix.mul_apply,Matrix.one_apply,
        Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im, Complex.div_re,Complex.div_im,
        Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  all_goals try nlinarith only [a5_b5_sum,a5_b5_prod,a5_b5_sq,a5_quad,b5_quad,s5_sq,t5_sq]
  all_goals
    try nlinarith only [a5_b5_sum,a5_b5_prod,a5_b5_sq,a5_quad,b5_quad,s5_sq,t5_sq,
      s5_t5, congrArg (fun x=>x*s5) s5_t5,
      congrArg (fun x=>x*t5) s5_t5]

set_option maxHeartbeats 1800000 in
lemma c5_basis_right : c5InvRaw*c5BasisRaw=1 := by
  ext i j
  apply Complex.ext
  all_goals
    fin_cases i <;> fin_cases j <;>
      norm_num [c5BasisRaw,c5InvRaw,c5A,c5B,c5S,c5T, Matrix.mul_apply,Matrix.one_apply,
        Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im, Complex.div_re,Complex.div_im,
        Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  all_goals try nlinarith only [a5_b5_sum,a5_b5_prod,a5_b5_sq,a5_quad,b5_quad,s5_sq,t5_sq]

def c5Basis : (Matrix (Fin 5) (Fin 5) ℂ)ˣ := ⟨c5BasisRaw,c5InvRaw,c5_basis_left,c5_basis_right⟩

def c5Eigen : Fin 5→ℝ := ![3,c5Phi,c5Psi,c5Phi,c5Psi]

lemma a5_eigen1 : 1+2*a5=c5Phi := by unfold a5 c5Phi; ring
lemma b5_eigen1 : 1+2*b5=c5Psi := by unfold b5 c5Psi; ring

lemma s5_linear3 : s5=t5*c5Phi := by
  rw [s5_t5]
  unfold c5Phi a5
  linear_combination -(s5/4)* Real.sq_sqrt (by norm_num:(0:ℝ)≤5)
lemma s5_linear4 : t5= -(s5*c5Psi) := by
  rw [s5_t5]
  unfold c5Psi a5
  ring

set_option maxHeartbeats 1000000 in
lemma c5_eigen_eq : c5Shift*c5BasisRaw=c5BasisRaw*Matrix.diagonal (fun i=>(c5Eigen i:ℂ)) := by
  ext i j
  apply Complex.ext
  all_goals
    fin_cases i <;> fin_cases j <;>
      norm_num [c5Shift,c5BasisRaw,c5Eigen,c5A,c5B,c5S,c5T,Matrix.mul_apply,Matrix.diagonal,
        Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im, Complex.div_re,Complex.div_im,
        Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  all_goals try nlinarith only [s5_linear1,s5_linear2,s5_linear3,s5_linear4]
  all_goals try simp only [←a5_eigen1,←b5_eigen1]
  all_goals nlinarith only [a5_b5_sum,a5_b5_prod,a5_quad,b5_quad]

theorem c5_spectral :
    c5Shift=(c5Basis:Matrix (Fin 5) (Fin 5) ℂ)*Matrix.diagonal (fun i=>(c5Eigen i:ℂ))*
      (↑c5Basis⁻¹:Matrix (Fin 5) (Fin 5) ℂ) := by
  change c5Shift=c5BasisRaw*Matrix.diagonal _*c5InvRaw
  rw [←c5_eigen_eq,mul_assoc,c5_basis_left,mul_one]

#print axioms c5_spectral
end FractalFisher
