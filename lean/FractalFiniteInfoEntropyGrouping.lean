import FractalFiniteInfoEntropyDensityBounds
import FractalInformationBounds
import FractalTimeGrouping

noncomputable section
open Classical Finset MeasureTheory Polynomial
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalCesaro FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalTimeGrouping
set_option backward.isDefEq.respectTransparency false
variable {S L : Type*} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]

def groupedAmp (f:S→L) (a:S→ℂ) (k:L) : ℂ :=
  (Real.sqrt (groupMass f a k):ℂ)

lemma groupedAmp_mass (f:S→L) (a:S→ℂ) (k:L) :
    Complex.normSq (groupedAmp f a k)=groupMass f a k := by
  unfold groupedAmp
  rw [Complex.normSq_ofReal,Real.mul_self_sqrt]
  exact sum_nonneg fun i _=>ite_nonneg (Complex.normSq_nonneg _) le_rfl

lemma groupedAmp_norm (f:S→L) (a:S→ℂ) (ha:∑ i,Complex.normSq (a i)=1) :
    ∑ k,Complex.normSq (groupedAmp f a k)=1 := by
  simp_rw [groupedAmp_mass]
  exact (FractalInformationBounds.groupMass_sum f a).trans ha

lemma timedDensity_group (ν:Measure ℝ) [IsProbabilityMeasure ν] (f:S→L) (a:S→ℂ)
    (e:L→ℝ) (T:ℝ) :
    timedDensity ν (e∘f) a T=groupMatrix f a*kernel e (fun g=>timingChar ν (T*g))*(groupMatrix f a)ᴴ := by
  rw [groupMatrix_kernel]
  ext i j
  exact timedDensity_entry ν (e∘f) a T i j

lemma groupedAmp_matrix (f:S→L) (a:S→ℂ) :
    groupMatrix id (groupedAmp f a)=Matrix.diagonal (groupedAmp f a) := by
  ext i j
  by_cases h:i=j
  · subst j
    simp [groupMatrix,Matrix.diagonal_apply_eq]
  · simp [groupMatrix,Matrix.diagonal_apply_ne _ h,h]

lemma groupedAmp_diagonal_sq (f:S→L) (a:S→ℂ) :
    Matrix.diagonal (groupedAmp f a)*Matrix.diagonal (groupedAmp f a)=
      Matrix.diagonal (fun k=>(groupMass f a k:ℂ)) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  unfold groupedAmp
  rw [←Complex.ofReal_mul,Real.mul_self_sqrt]
  exact sum_nonneg fun i _=>ite_nonneg (Complex.normSq_nonneg _) le_rfl

/-- Exact nonzero spectrum of actual finite-window mixed density after
grouping by any spectral label. This derives the polynomial dimension
entropy reduction, without assuming group amplitudes normalized or
ignoring zero-mass groups. -/
theorem grouped_timedEntropy (ν:Measure ℝ) [IsProbabilityMeasure ν] (f:S→L) (a:S→ℂ)
    (e:L→ℝ) (T:ℝ) :
    spectralEntropy (timedDensity ν (e∘f) a T) (timedDensity_psd ν (e∘f) a T).isHermitian =
      spectralEntropy (timedDensity ν e (groupedAmp f a) T) (timedDensity_psd ν e (groupedAmp f a) T).isHermitian := by
  let G:=groupMatrix f a
  let K:=kernel e (fun g=>timingChar ν (T*g))
  let D:=Matrix.diagonal (groupedAmp f a)
  have hA : timedDensity ν (e∘f) a T=G*K*Gᴴ := timedDensity_group ν f a e T
  have hB : timedDensity ν e (groupedAmp f a) T=D*K*D := by
    have he:=timedDensity_group ν id (groupedAmp f a) e T
    rw [groupedAmp_matrix] at he
    change timedDensity ν e (groupedAmp f a) T=D*K*Dᴴ at he
    have hd:Dᴴ=D:=by
      unfold D
      rw [Matrix.diagonal_conjTranspose]
      congr 1
    simpa [hd] using he
  rw [←rootEntropy_charpoly,←rootEntropy_charpoly,hA,hB]
  have h₁:=congrArg rootEntropy (Matrix.charpoly_mul_comm' (G*K) Gᴴ)
  rw [rootEntropy_mul_X _ (Matrix.charpoly_monic _).ne_zero,
      rootEntropy_mul_X _ (Matrix.charpoly_monic _).ne_zero] at h₁
  rw [←Matrix.mul_assoc,show Gᴴ*G=Matrix.diagonal (fun k=>(groupMass f a k:ℂ)) from groupGram f a] at h₁
  rw [h₁,Matrix.charpoly_mul_comm (D*K) D,←Matrix.mul_assoc,show D*D=Matrix.diagonal (fun k=>(groupMass f a k:ℂ)) from groupedAmp_diagonal_sq f a]

#print axioms groupedAmp_norm
#print axioms timedDensity_group
#print axioms grouped_timedEntropy
end FractalFiniteInfoEntropy
