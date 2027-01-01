import FractalFiniteInfoEntropyQMINormalization
import FractalFiniteInfoRenyiRealLog
import FractalFiniteInfoEntropyPureUnitary

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
open FractalEnergyEntropy FractalSignedLattice FractalFourierCube FractalLatticeMoment FractalIIDMoments FractalTimeCLT FractalPurity FractalCesaro FractalPairEntropy FractalOverlap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {k:ℕ}

lemma pureOrder_coeff_congr {S R:Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype R] [DecidableEq R] [Nonempty R]
    (E E':S→ℝ) (F F':R→ℝ) (a:S→ℂ) (b:R→ℂ) (t t' q:ℝ)
    (h:coeffMat E F a b t=coeffMat E' F' a b t'):
    pureOrder E F a b t q=pureOrder E' F' a b t' q:=by
  rw [←matrixPureOrder_eq E F a b t q,←matrixPureOrder_eq E' F' a b t' q,h]

lemma repair_pureOrder (e:Fin k→ℝ) (b:Fin k→ℂ) (he:∀ i,b i≠0→e i≠0)
    (a c:ℕ) (T q:ℝ) [Nonempty (Fin k)]:
    pureOrder (energy (K:=Fin a) (repairSpectrum e)) (energy (K:=Fin c) (repairSpectrum e))
      (wordAmp b) (wordAmp b) T q =
    pureOrder (energy (K:=Fin a) e) (energy (K:=Fin c) e) (wordAmp b) (wordAmp b) T q:=by
  apply pureOrder_coeff_congr (energy (K:=Fin a) (repairSpectrum e)) (energy (K:=Fin a) e) (energy (K:=Fin c) (repairSpectrum e)) (energy (K:=Fin c) e) (wordAmp b) (wordAmp b) T T q
  ext i j
  unfold coeffMat
  by_cases hi:wordAmp b i=0
  · simp [hi]
  by_cases hj:wordAmp b j=0
  · simp [hj]
  unfold energy
  rw [repair_word_energy_amp e b he i hi,repair_word_energy_amp e b he j hj]

lemma pureOrder_scale {S R:Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype R] [DecidableEq R] [Nonempty R]
    (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t q c:ℝ):
    pureOrder (fun i=>c*E i) F a b t q=pureOrder E F a b (c*t) q:=by
  apply pureOrder_coeff_congr (fun i=>c*E i) E F F a b t (c*t) q
  ext i j
  unfold coeffMat phase
  apply congrArg (fun x=>a i*b j*x)
  apply congrArg Complex.exp
  push_cast
  ring


#print axioms repair_pureOrder
#print axioms pureOrder_scale
end FractalFiniteInfoEntropy
