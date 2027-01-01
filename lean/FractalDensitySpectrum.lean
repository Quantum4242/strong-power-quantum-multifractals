import FractalShannon
import FractalPurity

/-! Exact entropy of quantum dephasing. Grouping degenerate energy
eigenvectors gives a rectangular Gram matrix whose nonzero eigenvalues
are precisely the group masses, including all multiplicities. -/
noncomputable section
open Finset Classical Filter MeasureTheory Polynomial
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalDensitySpectrum
open FractalEntropyFinite FractalCesaro
variable {S L:Type*} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]

def groupMatrix (E:S→L) (a:S→ℂ) : Matrix S L ℂ :=
    fun i k=>if E i=k then a i else 0

def groupMass (E:S→L) (a:S→ℂ) (k:L) : ℝ :=
    ∑ i,if E i=k then Complex.normSq (a i) else 0

def dephaseDensity (E:S→L) (a:S→ℂ) : Matrix S S ℂ :=
    fun i j=>if E i=E j then a i*conj (a j) else 0

theorem groupDensity (E:S→L) (a:S→ℂ) :
    groupMatrix E a*(groupMatrix E a)ᴴ=dephaseDensity E a := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,Complex.star_def,groupMatrix,dephaseDensity]
  by_cases h:E i=E j
  · rw [if_pos h,Finset.sum_eq_single (E i)]
    · simp [h]
    · intro k hk hki
      have hi:E i≠k:=Ne.symm hki
      simp [hi]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hi:E i=k
    · have hj:E j≠k:=fun he=>h (hi.trans he.symm)
      simp [hi,hj]
    · simp [hi]

theorem groupGram (E:S→L) (a:S→ℂ) :
    (groupMatrix E a)ᴴ*groupMatrix E a=
      Matrix.diagonal (fun k=>(groupMass E a k:ℂ)) := by
  ext k l
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,Complex.star_def,groupMatrix]
  by_cases h:k=l
  · subst l
    rw [Matrix.diagonal_apply,if_pos rfl,groupMass,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases he:E i=k
    · simp [he,mul_comm (conj (a i)),Complex.mul_conj]
    · simp [he]
  · rw [Matrix.diagonal_apply,if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases he:E i=k
    · have hn:E i≠l:=fun hl=>h (he.symm.trans hl)
      simp [he,h,hn]
    · simp [he]

theorem density_hermitian (E:S→L) (a:S→ℂ) :
    (dephaseDensity E a).IsHermitian := by
  rw [←groupDensity]
  exact Matrix.isHermitian_mul_conjTranspose_self _

/-- Average pure-state density entries in the actual evolution of a
diagonal Hamiltonian. This is the exact time integral, not an assumed
energy filter. The basis vectors may have arbitrary complex amplitudes. -/
theorem density_cesaro (E:S→ℝ) (a:S→ℂ) (i j:S) :
    Tendsto (fun T:ℝ=>avg (fun t=>(a i*phase (E i) t)*conj (a j*phase (E j) t)) T)
      atTop (𝓝 (if E i=E j then a i*conj (a j) else 0)) := by
  have he (t:ℝ) : (a i*phase (E i) t)*conj (a j*phase (E j) t)=
      (a i*conj (a j))*phase (E i-E j) t := by
    rw [map_mul,←phase_sub]
    ring
  simp_rw [he,FractalPurity.avg_constMul]
  simpa [sub_eq_zero,mul_ite] using (filter_limit (E i-E j)).const_mul (a i*conj (a j))

def spectralEntropy (A:Matrix S S ℂ) (hA:A.IsHermitian) : ℝ :=
  entropy hA.eigenvalues

def rootEntropy (P:ℂ[X]) : ℝ :=
  (P.roots.map (fun z=>Real.negMulLog z.re)).sum

theorem rootEntropy_charpoly (A:Matrix S S ℂ) (hA:A.IsHermitian) :
    rootEntropy A.charpoly=spectralEntropy A hA := by
  unfold rootEntropy spectralEntropy entropy
  rw [hA.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  rfl

theorem rootEntropy_mul_X (P:ℂ[X]) (hp:P≠0) (n:ℕ) :
    rootEntropy (X^n*P)=rootEntropy P := by
  unfold rootEntropy
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp),
    Polynomial.roots_X_pow,Multiset.map_add,Multiset.sum_add,Multiset.map_nsmul,Multiset.sum_nsmul]
  simp

theorem rootEntropy_diagonal (d:L→ℝ) :
    rootEntropy (Matrix.diagonal (fun k=>(d k:ℂ))).charpoly=entropy d := by
  unfold rootEntropy
  rw [Matrix.charpoly_diagonal,Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
    (fun i _=>Polynomial.X_sub_C_ne_zero _))]
  simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,Multiset.map_map]
  rfl

/-- Exact von Neumann entropy of the Cesaro global density in an
energy eigenbasis. Zero eigenvalues added by degeneracies contribute
zero, so no rank or nonzero-energy assumption is imposed. -/
theorem dephase_entropy (E:S→L) (a:S→ℂ) :
    spectralEntropy (dephaseDensity E a) (density_hermitian E a)=entropy (groupMass E a) := by
  have h:=Matrix.charpoly_mul_comm' (groupMatrix E a) (groupMatrix E a)ᴴ
  rw [groupDensity,groupGram] at h
  have hh:=congrArg rootEntropy h
  rw [rootEntropy_mul_X _ (Matrix.charpoly_monic _).ne_zero,
      rootEntropy_mul_X _ (Matrix.charpoly_monic _).ne_zero,
      rootEntropy_charpoly _ (density_hermitian E a),rootEntropy_diagonal] at hh
  exact hh

#print axioms groupDensity
#print axioms groupGram
#print axioms density_hermitian
#print axioms density_cesaro
#print axioms rootEntropy_charpoly
#print axioms rootEntropy_mul_X
#print axioms rootEntropy_diagonal
#print axioms dephase_entropy
end FractalDensitySpectrum
