import FractalFiniteInfoRenyiVisible
import FractalFiniteInfoEntropyPhysicalPure
import FractalArithmeticSpectrum
noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
open FractalEnergyEntropy FractalSignedLattice FractalFourierCube FractalLatticeMoment FractalIIDMoments FractalTimeCLT
open FractalSpectral
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {k:ℕ}

lemma strongVertexCoeff_ordinary (G:SimpleGraph (Fin k)) [DecidableRel G.Adj] (a d:ℕ) (x:Fin k) (t:ℝ):
    strongVertexCoeff (1+G.adjMatrix ℂ) a d x t =
      (fun i j=>CyclePilotMatrix.evolution ((strongGraph (K:=Fin (a+d)) G).adjMatrix ℂ) t (Fin.append i j) (fun _=>x)):=by
  ext i j
  unfold strongVertexCoeff
  rw [strongGraph_adj]
  congr 1
  all_goals apply Subsingleton.elim

/-- End-to-end pure-state critical entanglement for the actual vertex
Hamiltonian of a strong graph power with rational shifted adjacency.
All positive Rényi orders use the same rank and critical clock. -/
theorem actualVertex_pure_log (B:Matrix (Fin k) (Fin k) ℂ) (hB:B.IsHermitian)
    (Q:Matrix (Fin k) (Fin k) ℚ) (hQ:B=Q.map (algebraMap ℚ ℂ)) (x:Fin k)
    (hE:∀ i,physicalWeights B hB x i≠0→hB.eigenvalues i≠0)
    (hvar:0<variance (physicalWeights B hB x) (fun i=>Real.log |hB.eigenvalues i|))
    (A D:ℕ→ℕ) (η:ℝ) (hη:0<η) (hη1:η<1) (hAD:∀ n,A n+D n=n)
    (hAr:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η)):
    letI : Nonempty (Fin k):=⟨x⟩
    ∃ (r:ℕ) (v:Fin k→Label r) (L:(Fin r→ℤ)→ₗ[ℤ]ℝ) (j:Fin k),
      0<physicalWeights B hB x j ∧ v j=0 ∧ Function.Injective (decode L) ∧ Full (physicalWeights B hB x) v ∧
      (∀ i,physicalWeights B hB x i≠0→hB.eigenvalues i=hB.eigenvalues j*decode L (Multiplicative.ofAdd (v i))) ∧
      ∀ (ν:Measure ℝ) [IsProbabilityMeasure ν],ν ≪ volume → ∀ (s q:ℝ),0<q→∀ (c:ℕ→ℝ),(∀ n,0<c n) →
      let d:ℝ:=r/2
      let l:=if q<1 then d else if q=1 then d*((stdGauss:Measure ℝ).real (Ioi (-s))) else 0
      let H:=fun n t=>matrixPureOrder (strongVertexCoeff B (A n) (D n) x
         (c n*(criticalClock (physicalWeights B hB x) hB.eigenvalues c s n*t))) q/Real.log n
      TendstoInMeasure ν H atTop (fun _=>l) ∧ Tendsto (fun n=>∫ t,H n t ∂ν) atTop (𝓝 l):=by
  dsimp only
  letI : Nonempty (Fin k):=⟨x⟩
  let b:=vertexAmp B hB x
  have hW:law b=physicalWeights B hB x:=by
    funext i
    simp [b,law,vertexAmp,physicalWeights,Complex.normSq_conj]
  have hb:∑ i,Complex.normSq (b i)=1:=by
    change ∑ i,law b i=1
    rw [hW]
    exact physicalWeights_sum B hB x
  have he:∀ i,b i≠0→hB.eigenvalues i≠0:=by
    intro i hi
    apply hE i
    rw [←hW]
    exact fun hz=>hi (Complex.normSq_eq_zero.mp hz)
  have hv:0<variance (law b) (fun i=>Real.log |hB.eigenvalues i|):=hW.symm ▸ hvar
  obtain ⟨r,v,L,j,hj,hz,hi,hfull,hf,H⟩:=visible_realAlg_pure_log (Nat.zero_lt_of_lt x.isLt)
    hB.eigenvalues (rational_matrix_eigenvalues_integral Q B hB hQ) b hb he hv A D η hη hη1 hAD hAr
  rw [hW] at hj hfull hf H
  refine ⟨r,v,L,j,hj,hz,hi,hfull,hf,?_⟩
  intro ν inst hac s q hq c hc
  obtain ⟨hprob,hmean⟩:=H ν hac s q hq c hc
  have hEq (n:ℕ) (t:ℝ) : matrixPureOrder (strongVertexCoeff B (A n) (D n) x
      (c n*(criticalClock (physicalWeights B hB x) hB.eigenvalues c s n*t))) q=
      pureOrder (fun u:Fin (A n)→Fin k=>c n*energy hB.eigenvalues u)
        (energy (K:=Fin (D n)) hB.eigenvalues) (wordAmp b) (wordAmp b)
        (criticalClock (physicalWeights B hB x) hB.eigenvalues c s n*t) q :=
    strongVertex_pureOrder B hB (A n) (D n) x (c n) (criticalClock (physicalWeights B hB x) hB.eigenvalues c s n*t) q
  refine ⟨?_,?_⟩
  · apply TendstoInMeasure.congr_left (h_tendsto:=hprob)
    intro n
    exact Eventually.of_forall fun t=>congrArg (fun z:ℝ=>z/Real.log n) (hEq n t).symm
  · apply hmean.congr
    intro n
    exact integral_congr_ae (Eventually.of_forall fun t=>congrArg (fun z:ℝ=>z/Real.log n) (hEq n t).symm)
#print axioms actualVertex_pure_log
end FractalFiniteInfoEntropy
