import FractalLaplace
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
open Finset MeasureTheory Real Matrix Filter
open scoped Topology
namespace FractalLaplace
variable {r : ℕ}

theorem gram_factor (M : Matrix (Fin r) (Fin r) ℝ) (hM : M.PosDef) :
    ∃ L : Matrix (Fin r) (Fin r) ℝ, M = Lᵀ * L := by
  let U : Matrix (Fin r) (Fin r) ℝ := hM.isHermitian.eigenvectorUnitary
  let D := diagonal (fun i => √(hM.isHermitian.eigenvalues i))
  refine ⟨D * Uᵀ, ?_⟩
  have hd : Dᵀ * D = diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues : Fin r → ℝ) := by
    unfold D
    rw [diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hM.eigenvalues_pos i).le
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc U,hd]
  simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.spectral_theorem

theorem gaussian_covariance (M : Matrix (Fin r) (Fin r) ℝ) (hM : M.PosDef) :
    (∫ x : Space r, exp (-(x ⬝ᵥ (M *ᵥ x)))) = (√π)^r / √M.det := by
  obtain ⟨L,h⟩ := gram_factor M hM
  have hd : M.det = L.det^2 := by rw [h,det_mul,det_transpose,sq]
  have hn : L.det ≠ 0 := by
    have hh := hM.det_pos
    rw [hd] at hh
    exact fun e => by simp [e] at hh
  let f : Space r → ℝ := fun y => exp (-lengthSq y)
  have hf : Continuous f := by unfold f lengthSq; fun_prop
  have he (x : Space r) : exp (-(x ⬝ᵥ (M *ᵥ x))) = f (toLin' L x) := by
    rw [h,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
    simp [f,lengthSq,dotProduct,pow_two]
  have hi : (∫ x, f x) = (√π)^r := by
    have ee (x : Space r) : f x = ∏ j, exp (-(1:ℝ) * x j ^ 2) := by
      simp [f,lengthSq,←Real.exp_sum]
    simp_rw [ee]
    rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => exp (-(1:ℝ)*x^2))]
    rw [integral_gaussian]; simp
  simp_rw [he]
  rw [←integral_map (toLin' L).continuous_of_finiteDimensional.measurable.aemeasurable
    hf.aestronglyMeasurable,Real.map_matrix_volume_pi_eq_smul_volume_pi hn,
    integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),hi,hd,Real.sqrt_sq_eq_abs,
    abs_inv,smul_eq_mul,div_eq_mul_inv,mul_comm]

#print axioms gram_factor
#print axioms gaussian_covariance
end FractalLaplace
