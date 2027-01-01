import FractalTimeGraphClock
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Classical Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalProduct FractalDensitySpectrum FractalWindowKernel FractalArithmetic FractalFiniteInfoEntropy FractalSpectral FractalPhysical FractalCesaro
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem dephasedPosition_physical (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (n:ℕ) (y:Fin n→V):
    (dephasedPosition (specBasis B hB:Matrix V V ℂ) x hB.eigenvalues n y:ℂ)=
      dephased hB.eigenvalues (specBasis B hB) y (fun _=>x) := by
  rw [dephasedPosition_entry]
  unfold FractalPhysical.dephased
  let U:=specBasis B hB
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.sum_mul,Matrix.conjTranspose_apply,Complex.star_def]
  rw [sum_comm]
  have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)) := Subsingleton.elim _ _
  rw [hf]
  apply sum_congr rfl
  intro w hw
  apply sum_congr rfl
  intro v hv
  unfold dephaseDensity wordAmp tensor ampCoeff energy
  by_cases h:(∏ i,hB.eigenvalues (w i))=(∏ i,hB.eigenvalues (v i))
  · simp only [h,if_true,map_prod,map_mul,starRingEnd_self_apply,Finset.prod_mul_distrib]
    have hi : (↑(specBasis B hB)⁻¹:Matrix V V ℂ) = (specBasis B hB:Matrix V V ℂ)ᴴ := rfl
    rw [hi]
    simp only [Matrix.conjTranspose_apply,Complex.star_def,starRingEnd_self_apply]
    ring
  · simp [h]

theorem actual_graph_cesaro_position (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (n:ℕ) (y:Fin n→V):
    Tendsto (fun T:ℝ=>avg (fun t=> (Complex.normSq
      (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B) t y (fun _=>x)):ℂ)) T)
      atTop (𝓝 ((dephasedPosition (specBasis B hB:Matrix V V ℂ) x hB.eigenvalues n y:ℂ))) := by
  rw [dephasedPosition_physical]
  have h:=actual_strong_cesaro (K:=Fin n) B (specBasis B hB) hB.eigenvalues (spec_decomposition B hB) y (fun _=>x)
  have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  rw [hf] at h
  exact h

#print axioms dephasedPosition_physical
#print axioms actual_graph_cesaro_position
end FractalTimeGrouping
