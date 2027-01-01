import FractalFiniteInfoRenyiFlags
import FractalFiniteInfoEntropyTimedBlocks
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy FractalPurity FractalCesaro
variable {S R J:Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] [Nonempty R] [Fintype J] [DecidableEq J]

def pureMoment (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ) :=
  moment (reduced_hermitian E F a b t).eigenvalues α

lemma coeff_normSq (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ) (i:S) (j:R):
    Complex.normSq (coeffMat E F a b t i j)=Complex.normSq (a i)*Complex.normSq (b j):=by
  unfold coeffMat
  rw [Complex.normSq_mul,Complex.normSq_mul,show Complex.normSq (phase (E i*F j) t)=1 by rw [←Complex.sq_norm,phase_norm]; norm_num]
  ring

lemma pureFlagMass (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ)
    (g:R→J) (r:J) (ha:∑ i,Complex.normSq (a i)=1):
    flagWeight (partMatrix (coeffMat E F a b t) g) r=partMass b g r:=by
  unfold flagWeight partMatrix partMass
  have he (i:S) (j:R):Complex.normSq (if g j=r then coeffMat E F a b t i j else 0)=
      Complex.normSq (a i)*(if g j=r then Complex.normSq (b j) else 0):=by
    split_ifs <;> simp [coeff_normSq]
  simp_rw [he,←mul_sum,←sum_mul,ha,one_mul]

lemma pureFlagBlock (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ)
    (g:R→J) (r:J) (ha:∑ i,Complex.normSq (a i)=1):
    flagBlock (partMatrix (coeffMat E F a b t) g) r=coeffMat E F a (partAmp b g r) t:=by
  ext i j
  unfold flagBlock
  rw [pureFlagMass E F a b t g r ha]
  unfold partMatrix coeffMat partAmp
  split_ifs <;> simp <;> ring

lemma pureFlagDensity (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ)
    (g:R→J) (r:J) (ha:∑ i,Complex.normSq (a i)=1):
    flagDensity (partMatrix (coeffMat E F a b t) g) r=reduced E F a (partAmp b g r) t:=by
  rw [flagDensity,pureFlagBlock E F a b t g r ha,reduced]

lemma pureRightMixture (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ)
    (g:R→J) (ha:∑ i,Complex.normSq (a i)=1) (hr:∀ r,0<partMass b g r):
    reduced E F a b t=∑ r,(partMass b g r:ℂ) • reduced E F a (partAmp b g r) t:=by
  have h:=flagDensity_mixture (partMatrix (coeffMat E F a b t) g)
      (fun r=>by rw [pureFlagMass E F a b t g r ha]; exact hr r)
  rw [partMatrix_gram] at h
  simp_rw [pureFlagMass E F a b t g _ ha,pureFlagDensity E F a b t g _ ha] at h
  exact h

theorem pureMoment_right_low (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ)
    (g:R→J) (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hr:∀ r,0<partMass b g r) (hα:0≤α) (hα1:α≤1):
    ∑ r,partMass b g r*pureMoment E F a (partAmp b g r) t α≤pureMoment E F a b t α:=by
  let A:=fun r=>reduced E F a (partAmp b g r) t
  let hA:∀ r,(A r).PosSemidef:=fun r=>Matrix.posSemidef_self_mul_conjTranspose _
  let hm:(∑ r,(partMass b g r:ℂ) • A r).IsHermitian:=by
    rw [←pureRightMixture E F a b t g ha hr]
    exact reduced_hermitian E F a b t
  have h:=ensemble_moment_low A hA (partMass b g) (fun r=>(hr r).le) ((partMass_sum b g).trans hb) hm α hα hα1
  have he:moment hm.eigenvalues α=pureMoment E F a b t α:=by
    unfold pureMoment
    rw [←rootMoment_charpoly,←rootMoment_charpoly,←pureRightMixture E F a b t g ha hr]
  rw [he] at h
  exact h

theorem pureMoment_right_high (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ)
    (g:R→J) (ha:∑ i,Complex.normSq (a i)=1)
    (hr:∀ r,0<partMass b g r) (hα:1≤α) (r:J):
    (partMass b g r)^α*pureMoment E F a (partAmp b g r) t α≤pureMoment E F a b t α:=by
  let A:=fun r=>reduced E F a (partAmp b g r) t
  let hA:∀ r,(A r).PosSemidef:=fun r=>Matrix.posSemidef_self_mul_conjTranspose _
  let hm:(∑ r,(partMass b g r:ℂ) • A r).IsHermitian:=by
    rw [←pureRightMixture E F a b t g ha hr]
    exact reduced_hermitian E F a b t
  have h:=ensemble_moment_high_one A hA (partMass b g) (fun r=>(hr r).le) hm α hα r
  have he:moment hm.eigenvalues α=pureMoment E F a b t α:=by
    unfold pureMoment
    rw [←rootMoment_charpoly,←rootMoment_charpoly,←pureRightMixture E F a b t g ha hr]
  rw [he] at h
  exact h

#print axioms pureMoment_right_low
#print axioms pureMoment_right_high
end FractalFiniteInfoEntropy
