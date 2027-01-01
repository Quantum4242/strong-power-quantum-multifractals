import FractalTimeReturnEndpoint
import FractalTimeRationalTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Classical Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalProduct FractalDensitySpectrum FractalWindowKernel FractalArithmetic FractalFiniteInfoEntropy FractalSpectral FractalPhysical FractalCesaro FractalPhaseRigidity
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem wordGroup_wave (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (n:ℕ) (f:↥(energyLabels E n)→ℂ) (y:Fin n→V):
    wave (wordGroup U x E n) f y=
      ∑ w:Fin n→V, (∏ i,U (y i) (w i)*conj (U x (w i)))*f (energyLabelOf E n w) := by
  unfold wave wordGroup
  simp_rw [Matrix.mul_apply,Finset.sum_mul]
  rw [sum_comm]
  have hu : @Finset.univ (Fin n→V) (@Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _) = (Finset.univ :Finset (Fin n→V)):=congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  apply sum_congr rfl
  intro w hw
  rw [sum_eq_single (energyLabelOf E n w)]
  · simp [groupMatrix,tensor,wordAmp,prod_mul_distrib]
  · intro l hl hne
    simp [groupMatrix,Ne.symm hne]
  · simp

theorem graph_phase_readout (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (n:ℕ)
    (y:Fin n→V) (c T t:ℝ):
    Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B) (c*T*t) y (fun _=>x)) =
      Complex.normSq (maskedWave (wordGroup (specBasis B hB:Matrix V V ℂ) x hB.eigenvalues n)
        (fun l=>T*(c*l.val)) (fun _=>True) t y) := by
  let U:=specBasis B hB
  have he:=physical_amp (K:=Fin n) B U hB.eigenvalues (spec_decomposition B hB) (c*T*t) y (fun _=>x)
  have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  rw [hf] at he
  rw [he]
  unfold maskedWave
  simp only [if_true]
  rw [wordGroup_wave]
  have heq : amplitude (fun a:Fin n→V=>energy hB.eigenvalues a-1) (ampCoeff U y (fun _=>x)) (c*T*t)=
      phase (-c*T) t * (∑ w:Fin n→V,(∏ i,(U:Matrix V V ℂ) (y i) (w i)*conj ((U:Matrix V V ℂ) x (w i))) *
        phase (T*(c*(∏ i,hB.eigenvalues (w i)))) t) := by
    unfold amplitude ampCoeff
    rw [mul_sum]
    have hh:(@Finset.univ (Fin n→V) (@Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _))=(Finset.univ :Finset (Fin n→V)):=congrArg (@Finset.univ _) (Subsingleton.elim _ _)
    apply sum_congr rfl
    intro w hw
    have hphase:phase (energy hB.eigenvalues w-1) (c*T*t)=phase (-c*T) t*phase (T*(c*(∏ i,hB.eigenvalues (w i)))) t:=by
      unfold energy
      rw [phase_add]
      unfold phase
      congr 1
      push_cast
      ring
    rw [hphase]
    have hi:(∏ i,(U:Matrix V V ℂ) (y i) (w i)*(↑U⁻¹:Matrix V V ℂ) (w i) x)=
        (∏ i,(U:Matrix V V ℂ) (y i) (w i)*conj ((U:Matrix V V ℂ) x (w i))) := by
      rfl
    rw [hi]
    ring
  rw [heq,Complex.normSq_mul]
  have hnorm:Complex.normSq (phase (-c*T) t)=1 := by rw [←Complex.sq_norm,phase_norm]; norm_num
  rw [hnorm,one_mul]
  rfl

#print axioms wordGroup_wave
#print axioms graph_phase_readout
end FractalTimeGrouping
