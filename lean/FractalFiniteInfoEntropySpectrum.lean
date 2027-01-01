import FractalDensitySpectrum
import FractalFiniteInfoRectangles
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

noncomputable section
open Classical Finset
open scoped Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]

def diagLaw (A:Matrix S S ℂ) (h:A.IsHermitian) (i j:S) : ℝ :=
  Complex.normSq ((h.eigenvectorUnitary : Matrix S S ℂ) i j)

lemma diagLaw_nonneg (A:Matrix S S ℂ) (h:A.IsHermitian) (i j:S) :
    0≤diagLaw A h i j := Complex.normSq_nonneg _

lemma diagLaw_row (A:Matrix S S ℂ) (h:A.IsHermitian) (i:S) :
    ∑ j,diagLaw A h i j=1 := by
  have hu:=Unitary.coe_mul_star_self h.eigenvectorUnitary
  have he:=congrArg (fun M:Matrix S S ℂ=>M i i) hu
  simp only [Matrix.mul_apply,Unitary.coe_star,Matrix.star_apply,Matrix.one_apply_eq,Complex.star_def,
    Complex.mul_conj,←Complex.ofReal_sum] at he
  unfold diagLaw
  exact_mod_cast he

lemma diagLaw_col (A:Matrix S S ℂ) (h:A.IsHermitian) (j:S) :
    ∑ i,diagLaw A h i j=1 := by
  have hu:=Unitary.coe_star_mul_self h.eigenvectorUnitary
  have he:=congrArg (fun M:Matrix S S ℂ=>M j j) hu
  simp only [Matrix.mul_apply,Unitary.coe_star,Matrix.star_apply,Matrix.one_apply_eq,Complex.star_def,
    mul_comm (conj _),Complex.mul_conj,←Complex.ofReal_sum] at he
  unfold diagLaw
  exact_mod_cast he

lemma diagonal_mixture (A:Matrix S S ℂ) (h:A.IsHermitian) (i:S) :
    (A i i).re=∑ j,diagLaw A h i j*h.eigenvalues j := by
  have he := congrArg (fun M : Matrix S S ℂ=> (M i i).re) h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,Matrix.mul_apply] at he
  simp only [Matrix.mul_diagonal, Unitary.coe_star,Matrix.star_apply, Complex.star_def] at he
  rw [he,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold diagLaw
  change (((h.eigenvectorUnitary : Matrix S S ℂ) i j) * (h.eigenvalues j:ℂ) * conj ((h.eigenvectorUnitary : Matrix S S ℂ) i j)).re = _
  rw [show ((h.eigenvectorUnitary : Matrix S S ℂ) i j * (h.eigenvalues j:ℂ) *
    conj ((h.eigenvectorUnitary : Matrix S S ℂ) i j)) =
    ((h.eigenvectorUnitary : Matrix S S ℂ) i j *
    conj ((h.eigenvectorUnitary : Matrix S S ℂ) i j))*(h.eigenvalues j:ℂ) by ring,
    Complex.mul_conj,←Complex.ofReal_mul,Complex.ofReal_re]

lemma diagonal_entropy (A:Matrix S S ℂ) (h:A.IsHermitian)
    (hp:∀ j,0≤h.eigenvalues j) :
    spectralEntropy A h≤entropy (fun i=>(A i i).re) := by
  unfold spectralEntropy entropy
  calc
    ∑ j,Real.negMulLog (h.eigenvalues j)
        = ∑ j,∑ i,diagLaw A h i j*Real.negMulLog (h.eigenvalues j) := by
          congr 1
          funext j
          rw [←Finset.sum_mul,diagLaw_col,one_mul]
    _ = ∑ i,∑ j,diagLaw A h i j*Real.negMulLog (h.eigenvalues j) := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      change _ ≤ Real.negMulLog (A i i).re
      rw [diagonal_mixture A h i]
      exact Real.concaveOn_negMulLog.le_map_sum
        (fun j _=>diagLaw_nonneg A h i j) (diagLaw_row A h i) (fun j _=>hp j)

lemma eigenvalues_sum_one (A:Matrix S S ℂ) (h:A.IsHermitian)
    (ht:A.trace=1) : ∑ j,h.eigenvalues j=1 := by
  have he:=h.trace_eq_sum_eigenvalues
  rw [ht] at he
  apply_fun Complex.re at he
  simp only [Complex.one_re,Complex.re_sum,Complex.ofReal_re] at he
  exact he.symm

lemma entropy_lower_purity (p:S→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) :
    -Real.log (∑ i,p i^2)≤entropy p := by
  have hpos : 0<∑ i,p i^2 := by
    apply lt_of_le_of_ne (Finset.sum_nonneg (fun i _=>sq_nonneg (p i)))
    intro hzero
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>sq_nonneg (p i))).mp hzero.symm
    have h : ∀ i,p i=0 := fun i=>by have :=hz i (mem_univ i); nlinarith
    simp [h] at hs
  have hs' : ∑ i∈univ.filter (fun i=>0<p i), p i=1 := by
    rw [Finset.sum_filter]
    simpa only [show ∀ i,(if 0<p i then p i else 0)=p i from fun i=>by split <;> linarith [hp i]] using hs
  have he := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t:=univ.filter (fun i=>0<p i))
    (fun i _=>hp i) hs' (fun i hi=> (mem_filter.mp hi).2)
  have he1 : ∑ i∈univ.filter (fun i=>0<p i), p i • p i = ∑ i,p i^2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_eq_mul,pow_two]
    split <;> rename_i h
    · rfl
    · have : p i=0 := by linarith [hp i]
      simp [this]
  have he2 : ∑ i∈univ.filter (fun i=>0<p i), p i • Real.log (p i) = -entropy p := by
    rw [Finset.sum_filter,entropy,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.negMulLog_def]
    simp only [smul_eq_mul]
    split <;> rename_i h
    · ring
    · have : p i=0 := by linarith [hp i]
      simp [this]
  rw [he1,he2] at he
  linarith

lemma trace_square (A:Matrix S S ℂ) (h:A.IsHermitian) :
    (A*A).trace=∑ j,(h.eigenvalues j:ℂ)^2 := by
  let U:Matrix S S ℂ := h.eigenvectorUnitary
  let D:Matrix S S ℂ := Matrix.diagonal (fun j=>(h.eigenvalues j:ℂ))
  have hA : A=U*D*star U:=by
    simpa [U,D,Unitary.conjStarAlgAut_apply,Function.comp_def] using h.spectral_theorem
  have hU : star U*U=1:=Unitary.coe_star_mul_self h.eigenvectorUnitary
  conv_lhs => rw [hA]
  rw [show (U*D*star U)*(U*D*star U)=U*(D*D)*star U by
    simp only [Matrix.mul_assoc]; rw [←Matrix.mul_assoc (star U) U, hU,one_mul]]
  rw [Matrix.trace_mul_cycle, hU,one_mul,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [D,pow_two]

lemma trace_square_purity (A:Matrix S S ℂ) (h:A.IsHermitian) :
    (A*A).trace=∑ i,∑ j,(Complex.normSq (A i j):ℂ) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [←Complex.mul_conj]
  congr 1
  exact (h.apply j i).symm

lemma reduced_hermitian (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ) :
    (FractalPurity.reduced E F a b t).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self _

lemma reduced_diagonal (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ)
    (hb:∑ j,Complex.normSq (b j)=1) (i:S) :
    FractalPurity.reduced E F a b t i i = (Complex.normSq (a i):ℂ) := by
  rw [FractalPurity.reduced_entry]
  simp only [sub_self,zero_mul,FractalCesaro.amplitude,FractalCesaro.phase,
    Complex.ofReal_zero,zero_mul,mul_zero,Complex.exp_zero,mul_one,FractalPurity.weights,
    Complex.mul_conj,←Complex.ofReal_sum,hb,Complex.ofReal_one,mul_one]

/-- Actual reduced-state entropy is bounded above by the spectral-coordinate
probability entropy and below by its measured second moment. -/
theorem actual_entropy_bounds (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1) :
    -Real.log (FractalPurity.purity E F a b t).re ≤
      spectralEntropy (FractalPurity.reduced E F a b t) (reduced_hermitian E F a b t) ∧
    spectralEntropy (FractalPurity.reduced E F a b t) (reduced_hermitian E F a b t) ≤
      entropy (fun i=>Complex.normSq (a i)) := by
  let A:=FractalPurity.reduced E F a b t
  let h:=reduced_hermitian E F a b t
  have hp : ∀ j,0≤h.eigenvalues j :=
    Matrix.eigenvalues_self_mul_conjTranspose_nonneg _
  have ht : A.trace=1 := by
    unfold A Matrix.trace Matrix.diag
    simp_rw [reduced_diagonal E F a b t hb]
    rw [←Complex.ofReal_sum,ha,Complex.ofReal_one]
  have he := eigenvalues_sum_one A h ht
  refine ⟨?_,?_⟩
  · have hh := trace_square A h
    rw [trace_square_purity A h] at hh
    change FractalPurity.purity E F a b t= _ at hh
    apply_fun Complex.re at hh
    simp only [Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re] at hh
    rw [hh]
    exact entropy_lower_purity _ hp he
  · have hh := diagonal_entropy A h hp
    simpa only [A,reduced_diagonal E F a b t hb,Complex.ofReal_re] using hh

#print axioms trace_square
#print axioms trace_square_purity
#print axioms actual_entropy_bounds
#print axioms diagonal_mixture
#print axioms diagonal_entropy
#print axioms eigenvalues_sum_one
#print axioms entropy_lower_purity
end FractalFiniteInfoEntropy
