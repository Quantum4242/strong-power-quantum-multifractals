import FractalFiniteInfoEntropyConcavity

noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
set_option backward.isDefEq.respectTransparency false
open FractalDensitySpectrum FractalEntropyFinite
variable {S R T : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] [Fintype T]

def flagWeight (B:Matrix S (R×T) ℂ) (r:R) : ℝ :=
  ∑ i,∑ j,Complex.normSq (B i (r,j))

def flagBlock (B:Matrix S (R×T) ℂ) (r:R) : Matrix S T ℂ :=
  fun i j=>B i (r,j)/(Real.sqrt (flagWeight B r):ℂ)

def flagDensity (B:Matrix S (R×T) ℂ) (r:R) : Matrix S S ℂ :=
  flagBlock B r*(flagBlock B r)ᴴ

lemma flagWeight_nonneg (B:Matrix S (R×T) ℂ) (r:R) : 0≤flagWeight B r :=
  sum_nonneg fun i _=>sum_nonneg fun j _=>Complex.normSq_nonneg _

lemma flagWeight_total (B:Matrix S (R×T) ℂ) :
    ∑ r,flagWeight B r=∑ i,∑ z,Complex.normSq (B i z) := by
  unfold flagWeight
  rw [Finset.sum_comm]
  simp_rw [Fintype.sum_prod_type]

lemma flagBlock_norm (B:Matrix S (R×T) ℂ) (r:R) (hr:0<flagWeight B r) :
    ∑ i,∑ j,Complex.normSq (flagBlock B r i j)=1 := by
  unfold flagBlock
  simp only [Complex.normSq_div,Complex.normSq_ofReal,Real.mul_self_sqrt hr.le]
  simp_rw [←Finset.sum_div]
  change flagWeight B r/flagWeight B r=1
  exact div_self hr.ne'

lemma gram_trace_norm (B:Matrix S T ℂ) :
    (B*Bᴴ).trace=(∑ i,∑ j,Complex.normSq (B i j):ℝ) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.mul_conj,Complex.ofReal_sum]

lemma flagDensity_psd (B:Matrix S (R×T) ℂ) (r:R) :
    (flagDensity B r).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _

lemma flagDensity_trace (B:Matrix S (R×T) ℂ) (r:R) (hr:0<flagWeight B r) :
    (flagDensity B r).trace=1 := by
  rw [flagDensity,gram_trace_norm,flagBlock_norm B r hr,Complex.ofReal_one]

lemma flagDensity_mixture (B:Matrix S (R×T) ℂ) (hr:∀ r,0<flagWeight B r) :
    B*Bᴴ=∑ r,(flagWeight B r:ℂ) • flagDensity B r := by
  ext i k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Fintype.sum_prod_type, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    flagDensity,flagBlock,map_div,Complex.conj_ofReal,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  have hn : (Real.sqrt (flagWeight B r):ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.2 (hr r)).ne'
  have hh : (Real.sqrt (flagWeight B r):ℂ)*(Real.sqrt (flagWeight B r):ℂ) = (flagWeight B r:ℂ) := by
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (hr r).le]
  change B i (r,j)*conj (B k (r,j))=(flagWeight B r:ℂ)*((B i (r,j)/(Real.sqrt (flagWeight B r):ℂ))*conj (B k (r,j)/(Real.sqrt (flagWeight B r):ℂ)))
  have hd (z:ℂ) (s:ℝ) : conj (z/(s:ℂ))=conj z/(s:ℂ) := by simp
  rw [hd,←hh]
  field_simp

/-- For an actual column-projective flag, the pure entanglement entropy
differs from the weighted within-flag entropies by at most the Shannon
entropy of the classical flag. This does not assume an entropy theorem
for the given state: the two trace-one mixture inequalities are proved. -/
theorem flag_entropy_sandwich (B:Matrix S (R×T) ℂ)
    (hr:∀ r,0<flagWeight B r) (hn:∑ i,∑ z,Complex.normSq (B i z)=1) :
    let innerEntropy:=∑ r,flagWeight B r*
      spectralEntropy (flagDensity B r) (flagDensity_psd B r).isHermitian
    innerEntropy≤spectralEntropy (B*Bᴴ) (Matrix.isHermitian_mul_conjTranspose_self B) ∧
    spectralEntropy (B*Bᴴ) (Matrix.isHermitian_mul_conjTranspose_self B)≤
      entropy (flagWeight B)+innerEntropy := by
  dsimp only
  let h:=fun r=>flagDensity_psd B r
  let hm:(∑ r,(flagWeight B r:ℂ) • flagDensity B r).IsHermitian:= by
    rw [←flagDensity_mixture B hr]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  have he : spectralEntropy (B*Bᴴ) (Matrix.isHermitian_mul_conjTranspose_self B) =
      spectralEntropy (∑ r,(flagWeight B r:ℂ) • flagDensity B r) hm:=by
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly,flagDensity_mixture B hr]
  rw [he]
  exact ⟨ensemble_entropy_lower (flagDensity B) h (flagWeight B)
      (fun r=>(hr r).le) ((flagWeight_total B).trans hn) hm,
    ensemble_entropy_upper (flagDensity B) (fun r=>(h r).isHermitian) (flagWeight B)
      (fun r=>(hr r).le) (fun r=>(h r).eigenvalues_nonneg)
      (fun r=>flagDensity_trace B r (hr r)) hm⟩

#print axioms flagWeight_total
#print axioms flagBlock_norm
#print axioms flagDensity_mixture
#print axioms flag_entropy_sandwich
end FractalFiniteInfoEntropy
