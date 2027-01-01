import FractalFiniteInfoEntropyRenyi

noncomputable section
open Classical Finset
open scoped Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

def ensembleMatrix (A:R→Matrix S S ℂ) (h:∀ r,(A r).IsHermitian)
    (w:R→ℝ) : Matrix S (R×S) ℂ :=
  fun i r=>(Real.sqrt (w r.1*(h r.1).eigenvalues r.2):ℂ)*
    ((h r.1).eigenvectorUnitary : Matrix S S ℂ) i r.2

lemma ensembleMatrix_gram (A:R→Matrix S S ℂ) (h:∀ r,(A r).IsHermitian)
    (w:R→ℝ) (hw:∀ r,0≤w r) (hp:∀ r j,0≤(h r).eigenvalues j) :
    ensembleMatrix A h w*(ensembleMatrix A h w)ᴴ =
      ∑ r,(w r:ℂ) • A r := by
  ext i k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,ensembleMatrix,
    Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  have hA := congrArg (fun M:Matrix S S ℂ=>M i k) (h r).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,Matrix.mul_apply] at hA
  simp only [Matrix.mul_diagonal,
    Matrix.star_apply,Complex.star_def,Function.comp_def,RCLike.ofReal] at hA
  rw [hA,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul,Complex.conj_ofReal]
  have hh : ((Real.sqrt (w r*(h r).eigenvalues j):ℝ):ℂ)*
      (Real.sqrt (w r*(h r).eigenvalues j):ℂ) =
      (w r:ℂ)*((h r).eigenvalues j:ℂ) := by
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (mul_nonneg (hw r) (hp r j)),Complex.ofReal_mul]
  rw [show ((Real.sqrt (w r*(h r).eigenvalues j):ℂ) *
      ((h r).eigenvectorUnitary:Matrix S S ℂ) i j) *
      ((Real.sqrt (w r*(h r).eigenvalues j):ℂ)*conj (((h r).eigenvectorUnitary:Matrix S S ℂ) k j)) =
      ((Real.sqrt (w r*(h r).eigenvalues j):ℂ)*(Real.sqrt (w r*(h r).eigenvalues j):ℂ)) *
      (((h r).eigenvectorUnitary:Matrix S S ℂ) i j)*conj (((h r).eigenvectorUnitary:Matrix S S ℂ) k j) by ring,hh]
  change (w r:ℂ)*((h r).eigenvalues j:ℂ)*((h r).eigenvectorUnitary:Matrix S S ℂ) i j*conj (((h r).eigenvectorUnitary:Matrix S S ℂ) k j) = (w r:ℂ)*(((h r).eigenvectorUnitary:Matrix S S ℂ) i j*((h r).eigenvalues j:ℂ)*conj (((h r).eigenvectorUnitary:Matrix S S ℂ) k j))
  ring

lemma ensembleMatrix_diag (A:R→Matrix S S ℂ) (h:∀ r,(A r).IsHermitian)
    (w:R→ℝ) (hw:∀ r,0≤w r) (hp:∀ r j,0≤(h r).eigenvalues j) (z:R×S) :
    (((ensembleMatrix A h w)ᴴ*ensembleMatrix A h w) z z).re =
      w z.1*(h z.1).eigenvalues z.2 := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,ensembleMatrix,map_mul,
    Complex.conj_ofReal]
  simp_rw [show ∀ i, (Real.sqrt (w z.1*(h z.1).eigenvalues z.2):ℂ) *
      conj (((h z.1).eigenvectorUnitary:Matrix S S ℂ) i z.2) *
      ((Real.sqrt (w z.1*(h z.1).eigenvalues z.2):ℂ) *
      ((h z.1).eigenvectorUnitary:Matrix S S ℂ) i z.2) =
      ((Real.sqrt (w z.1*(h z.1).eigenvalues z.2):ℂ)*(Real.sqrt (w z.1*(h z.1).eigenvalues z.2):ℂ)) *
      (((h z.1).eigenvectorUnitary:Matrix S S ℂ) i z.2 * conj (((h z.1).eigenvectorUnitary:Matrix S S ℂ) i z.2)) from fun i=>by ring]
  rw [←Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (hw _) (hp _ _))]
  simp_rw [Complex.mul_conj,←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.ofReal_re,←Finset.mul_sum]
  change w z.1*(h z.1).eigenvalues z.2 * (∑ i,diagLaw (A z.1) (h z.1) i z.2) = _
  rw [diagLaw_col,mul_one]

theorem ensemble_entropy_upper (A:R→Matrix S S ℂ) (h:∀ r,(A r).IsHermitian)
    (w:R→ℝ) (hw:∀ r,0≤w r) (hp:∀ r j,0≤(h r).eigenvalues j)
    (ht:∀ r,(A r).trace=1)
    (hm:(∑ r,(w r:ℂ) • A r).IsHermitian) :
    spectralEntropy (∑ r,(w r:ℂ) • A r) hm ≤
      entropy w+∑ r,w r*spectralEntropy (A r) (h r) := by
  let B:=ensembleMatrix A h w
  have hB:B*Bᴴ=∑ r,(w r:ℂ) • A r:=ensembleMatrix_gram A h w hw hp
  have hspec : spectralEntropy (∑ r,(w r:ℂ) • A r) hm =
    spectralEntropy (B*Bᴴ) (Matrix.isHermitian_mul_conjTranspose_self B) := by
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly,hB]
  rw [hspec,gram_entropy]
  apply (diagonal_entropy _ _ (Matrix.eigenvalues_conjTranspose_mul_self_nonneg B)).trans
  have hd : (fun z:R×S=>((Bᴴ*B) z z).re) = fun z=>w z.1*(h z.1).eigenvalues z.2 := by
    funext z
    exact ensembleMatrix_diag A h w hw hp z
  rw [hd]
  unfold entropy
  rw [Fintype.sum_prod_type]
  change ∑ r,entropy (fun j=>w r*(h r).eigenvalues j) ≤ _
  simp_rw [entropy_scale, eigenvalues_sum_one _ _ (ht _),one_mul]
  rw [Finset.sum_add_distrib]
  rfl

#print axioms ensembleMatrix_gram
#print axioms ensembleMatrix_diag
#print axioms ensemble_entropy_upper
end FractalFiniteInfoEntropy
