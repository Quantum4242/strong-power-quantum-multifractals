import FractalArithmeticVisible
import FractalFiniteInfoEntropyError
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate Matrix
namespace FractalArithmetic
open FractalTimeGrouping FractalFiniteInfoEntropy
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {S L:Type*} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]

/-- Schatten 1 norm restricted to Hermitian matrices: absolute eigenvalue sum. -/
def hermitianTraceNorm (A:Matrix S S ℂ) (h:A.IsHermitian):ℝ := ∑ j,|h.eigenvalues j|

def diagonalizingReadout (A:Matrix S S ℂ) (h:A.IsHermitian):Matrix S S ℂ :=
  (h.eigenvectorUnitary:Matrix S S ℂ)ᴴ

theorem diagonalizingReadout_isometry (A:Matrix S S ℂ) (h:A.IsHermitian):
    (diagonalizingReadout A h)ᴴ*diagonalizingReadout A h=1 := by
  unfold diagonalizingReadout
  rw [Matrix.conjTranspose_conjTranspose]
  exact Unitary.coe_mul_star_self h.eigenvectorUnitary

theorem diagonalizingReadout_diagonal (A:Matrix S S ℂ) (h:A.IsHermitian):
    diagonalizingReadout A h*A*(diagonalizingReadout A h)ᴴ=
      Matrix.diagonal (fun j=>(h.eigenvalues j:ℂ)) := by
  let Q:Matrix S S ℂ:=h.eigenvectorUnitary
  have hQ:Qᴴ*Q=1:=Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hA:A=Q*Matrix.diagonal (fun j=>(h.eigenvalues j:ℂ))*Qᴴ:=by
    simpa [Q,Unitary.conjStarAlgAut_apply,Function.comp_def,Matrix.star_eq_conjTranspose] using h.spectral_theorem
  change Qᴴ*A*(Qᴴ)ᴴ=_
  rw [Matrix.conjTranspose_conjTranspose]
  conv_lhs=>rw [hA]
  simp only [Matrix.mul_assoc]
  rw [hQ,Matrix.mul_one,←Matrix.mul_assoc,hQ,Matrix.one_mul]

theorem traceNorm_diagonalizing (A:Matrix S S ℂ) (h:A.IsHermitian):
    hermitianTraceNorm A h=∑ x,‖(diagonalizingReadout A h*A*(diagonalizingReadout A h)ᴴ) x x‖ := by
  rw [diagonalizingReadout_diagonal]
  simp [hermitianTraceNorm,Matrix.diagonal_apply_eq,Complex.norm_real,Real.norm_eq_abs]

theorem traceNorm_diagonal_le (A:Matrix S S ℂ) (h:A.IsHermitian)
    (U:Matrix S S ℂ) (hU:Uᴴ*U=1):
    ∑ x,‖(U*A*Uᴴ) x x‖ ≤ hermitianTraceNorm A h := by
  let Q:Matrix S S ℂ:=h.eigenvectorUnitary
  let W:=U*Q
  have hQ:Qᴴ*Q=1:=Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hW:Wᴴ*W=1:=by
    unfold W
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Uᴴ U Q,hU,Matrix.one_mul,hQ]
  have hA:A=Q*Matrix.diagonal (fun j=>(h.eigenvalues j:ℂ))*Qᴴ:=by
    simpa [Q,Unitary.conjStarAlgAut_apply,Function.comp_def,Matrix.star_eq_conjTranspose] using h.spectral_theorem
  have he:U*A*Uᴴ=W*Matrix.diagonal (fun j=>(h.eigenvalues j:ℂ))*Wᴴ:=by
    conv_lhs=>rw [hA]
    unfold W
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [he]
  have hcol (j:S):∑ i,Complex.normSq (W i j)=1:=by
    have hh:=wave_normSq_sum W (fun _=>1) (by rw [hW]; simp) (fun k=>if k=j then (1:ℂ) else 0)
    have hh' (i:S):wave W (fun k=>if k=j then (1:ℂ) else 0) i=W i j:=by unfold wave; simp [mul_ite]
    simp_rw [hh'] at hh
    simpa [apply_ite] using hh
  calc
    _≤∑ x,∑ j,Complex.normSq (W x j)*|h.eigenvalues j|:=by
      apply sum_le_sum
      intro x hx
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro j hj
      rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,←Complex.sq_norm]
      ring_nf
      exact le_rfl
    _=hermitianTraceNorm A h:=by
      rw [sum_comm]
      unfold hermitianTraceNorm
      simp_rw [←sum_mul,hcol,one_mul]

theorem traceNorm_grouped_le (B:Matrix S L ℂ) (p:L→ℝ) (F G:Matrix L L ℂ)
    (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (h:(B*F*Bᴴ-B*G*Bᴴ).IsHermitian) (ε:ℝ) (hε:0≤ε) (hFG:∀ k l,‖F k l-G k l‖≤ε):
    hermitianTraceNorm (B*F*Bᴴ-B*G*Bᴴ) h≤(Fintype.card L:ℝ)*ε := by
  let A:=B*F*Bᴴ-B*G*Bᴴ
  let U:=diagonalizingReadout A h
  let W:=U*B
  have hU:=diagonalizingReadout_isometry A h
  have hW:Wᴴ*W=Matrix.diagonal (fun k=>(p k:ℂ)):=by
    unfold W
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Uᴴ U B,hU,Matrix.one_mul,hgram]
  have hb (k:L):∑ x,Complex.normSq (W x k)=p k:=by
    have hh:=wave_normSq_sum W p hW (fun j=>if j=k then (1:ℂ) else 0)
    have he (x:S):wave W (fun j=>if j=k then (1:ℂ) else 0) x=W x k:=by unfold wave; simp [mul_ite]
    simp_rw [he] at hh
    simpa [apply_ite,mul_ite] using hh
  have he:U*A*Uᴴ=W*F*Wᴴ-W*G*Wᴴ:=by
    unfold A W
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  change hermitianTraceNorm A h≤_
  rw [traceNorm_diagonalizing A h]
  change (∑ x,‖(U*A*Uᴴ) x x‖)≤_
  rw [he]
  exact readout_error_grouped W F G p ε hε hb hs hFG

#print axioms diagonalizingReadout_diagonal
#print axioms traceNorm_diagonalizing
#print axioms traceNorm_diagonal_le
#print axioms traceNorm_grouped_le
end FractalArithmetic
