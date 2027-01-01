import FractalFiniteInfoRenyiRect
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy FractalPurity FractalCesaro
variable {S R I J:Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype R] [DecidableEq R] [Nonempty R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma coeffMat_swap (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ):
    coeffMat F E b a t=(coeffMat E F a b t)ᵀ:=by
  ext j i
  simp [coeffMat,mul_comm]

lemma reduced_swap (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ):
    reduced F E b a t=((coeffMat E F a b t)ᴴ*coeffMat E F a b t)ᵀ:=by
  unfold reduced
  rw [coeffMat_swap,Matrix.transpose_mul,Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]

lemma pureMoment_swap (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ) (hα:0<α):
    pureMoment E F a b t α=pureMoment F E b a t α:=by
  let B:=coeffMat E F a b t
  have hL : pureMoment E F a b t α = rootMoment (B*Bᴴ).charpoly α := by
    exact (rootMoment_charpoly (B*Bᴴ) (Matrix.isHermitian_mul_conjTranspose_self B) α).symm
  have hR : pureMoment F E b a t α = rootMoment (Bᴴ*B).charpoly α := by
    unfold pureMoment
    rw [←rootMoment_charpoly,reduced_swap,Matrix.charpoly_transpose]
  have hG : rootMoment (B*Bᴴ).charpoly α=rootMoment (Bᴴ*B).charpoly α := by
    rw [rootMoment_charpoly _ (Matrix.isHermitian_mul_conjTranspose_self B),
      rootMoment_charpoly _ (Matrix.isHermitian_conjTranspose_mul_self B)]
    exact gram_moment B α hα
  exact hL.trans (hG.trans hR.symm)

lemma pureMoment_nonneg (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ):
    0≤pureMoment E F a b t α:=by
  unfold pureMoment moment
  exact sum_nonneg fun i _=>Real.rpow_nonneg (Matrix.eigenvalues_self_mul_conjTranspose_nonneg _ i) _

theorem pureMoment_rectangle_low (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ)
    (f:S→I) (g:R→J) (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hf:∀ i,0<partMass a f i) (hg:∀ j,0<partMass b g j) (hα:0<α) (hα1:α≤1)
    (i:I) (j:J):
    (partMass a f i*partMass b g j)*pureMoment E F (partAmp a f i) (partAmp b g j) t α≤pureMoment E F a b t α:=by
  have h₁:=pureMoment_right_low E F a b t α g ha hb hg hα.le hα1
  have h₁':partMass b g j*pureMoment E F a (partAmp b g j) t α≤pureMoment E F a b t α:=
    (single_le_sum (fun r _=>mul_nonneg (hg r).le (pureMoment_nonneg E F a (partAmp b g r) t α)) (mem_univ j)).trans h₁
  have h₂:=pureMoment_right_low F E (partAmp b g j) a t α f (partAmp_norm b g j (hg j)) ha hf hα.le hα1
  have h₂':partMass a f i*pureMoment F E (partAmp b g j) (partAmp a f i) t α≤pureMoment F E (partAmp b g j) a t α:=
    (single_le_sum (fun r _=>mul_nonneg (hf r).le (pureMoment_nonneg F E (partAmp b g j) (partAmp a f r) t α)) (mem_univ i)).trans h₂
  rw [←pureMoment_swap E F (partAmp a f i) (partAmp b g j) t α hα,
    ←pureMoment_swap E F a (partAmp b g j) t α hα] at h₂'
  calc
    _ = partMass b g j*(partMass a f i*pureMoment E F (partAmp a f i) (partAmp b g j) t α):=by ring
    _ ≤ _ :=(mul_le_mul_of_nonneg_left h₂' (hg j).le).trans h₁'

theorem pureMoment_rectangle_high (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ)
    (f:S→I) (g:R→J) (ha:∑ i,Complex.normSq (a i)=1)
    (hf:∀ i,0<partMass a f i) (hg:∀ j,0<partMass b g j) (hα:1≤α)
    (i:I) (j:J):
    (partMass a f i*partMass b g j)^α*pureMoment E F (partAmp a f i) (partAmp b g j) t α≤pureMoment E F a b t α:=by
  have h₁:=pureMoment_right_high E F a b t α g ha hg hα j
  have h₂:=pureMoment_right_high F E (partAmp b g j) a t α f (partAmp_norm b g j (hg j)) hf hα i
  have hpos:0<α:=by linarith
  rw [←pureMoment_swap E F (partAmp a f i) (partAmp b g j) t α hpos,
    ←pureMoment_swap E F a (partAmp b g j) t α hpos] at h₂
  rw [Real.mul_rpow (hf i).le (hg j).le]
  calc
    _ = (partMass b g j)^α*((partMass a f i)^α*pureMoment E F (partAmp a f i) (partAmp b g j) t α):=by ring
    _ ≤ _ :=(mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg (hg j).le _)).trans h₁

#print axioms pureMoment_swap
#print axioms pureMoment_rectangle_low
#print axioms pureMoment_rectangle_high
end FractalFiniteInfoEntropy
