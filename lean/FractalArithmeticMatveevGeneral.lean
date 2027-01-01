import FractalArithmeticSpectrum
import FractalArithmeticField
import FractalArithmeticMatveev
import FractalArithmeticMatveevPhysical
import FractalArithmeticMatveevGrouping
import FractalArithmeticMatveevT6
noncomputable section
open Finset Classical Filter ProbabilityTheory MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalArithmetic
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalFiniteInfo FractalPhysical FractalProduct
open FractalCesaro FractalWindowKernel
variable {d:ℕ}

theorem realAlg_critical_return (hd:0<d) (e:Fin d→ℝ) (he:∀ i,IsIntegral ℚ (e i))
    (hE:∀ i,e i≠0) (p:Fin d→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hv:0<variance p (fun j=>Real.log |e j|)) (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ):
    Tendsto (fun n=>scalarReturn (prob p) (fun w:Fin n→Fin d=>c n*(∏ i,e (w i)))
       (criticalClock p e c s n)) atTop (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal^2:ℝ):ℂ)) := by
  letI:=spectrumField_numberField e he
  exact algebraic_critical_return hd (spectrumEmbedding e) (fieldLetter e) (fieldLetter_nonzero e hE)
    p hp hs hv c hc s

theorem realAlg_critical_physical (hd:0<d) (B:Matrix (Fin d) (Fin d) ℂ) (hB:B.IsHermitian) (x:Fin d)
    (he:∀ i,IsIntegral ℚ (hB.eigenvalues i)) (hE:∀ i,hB.eigenvalues i≠0)
    (hv:0<variance (physicalWeights B hB x) (fun j=>Real.log |hB.eigenvalues j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ):
    Tendsto (fun n=>letI : DecidableEq (Fin n) := Classical.decEq _;
      avg (fun t=>(Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B)
        (c n*t) (fun _=>x) (fun _=>x)):ℂ))
        (criticalClock (physicalWeights B hB x) hB.eigenvalues c s n))
    atTop (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal^2:ℝ):ℂ)) := by
  letI:=spectrumField_numberField hB.eigenvalues he
  exact algebraic_critical_physical hd (spectrumEmbedding hB.eigenvalues) (fieldLetter hB.eigenvalues)
    (fieldLetter_nonzero hB.eigenvalues hE) B hB x rfl hv c hc s

theorem realAlg_purity_profile (hd:0<d) (e:Fin d→ℝ) (he:∀ i,IsIntegral ℚ (e i)) (hE:∀ i,e i≠0)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (b:Fin d→ℂ) (m s:ℝ) (scale:ℕ→ℝ) (a zdepth:ℕ→ℕ) (α β z:ℝ) (hβ:β≠0)
    (hs:0<s) (hn:∀ n,0<scale n) (hb:∑ i,Complex.normSq (b i)=1)
    (h0:∑ i,Complex.normSq (b i)*((logMagnitude (e i)-m)/s)=0)
    (h1:∑ i,Complex.normSq (b i)*((logMagnitude (e i)-m)/s)^2=1)
    (hv:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |e j|))
    (hdepthA:Tendsto a atTop atTop) (hdepthB:Tendsto zdepth atTop atTop)
    (hcutA:Tendsto (fun n=>s*Real.sqrt (a n:ℝ)/scale n) atTop (𝓝 α))
    (hcutB:Tendsto (fun n=>s*Real.sqrt (zdepth n:ℝ)/scale n) atTop (𝓝 β))
    (hscale:Tendsto scale atTop atTop):
    Tendsto (fun n=>observedPurity ν (energy (K:=Fin (a n)) e) (energy (K:=Fin (zdepth n)) e)
      (wordAmp b) (wordAmp b) (Real.exp ((a n:ℝ)*m+(zdepth n:ℝ)*m+z*scale n))) atTop
      (𝓝 (survival (sumMinLaw (scaledProb stdGauss α) (scaledProb stdGauss β)) z:ℂ)) := by
  letI:=spectrumField_numberField e he
  exact algebraic_purity_profile hd (spectrumEmbedding e) (fieldLetter e) (fieldLetter_nonzero e hE)
    ν hac b m s scale a zdepth α β z hβ hs hn hb h0 h1 hv hdepthA hdepthB hcutA hcutB hscale


/-- Rational Hermitian base matrices, including integer graph adjacency
plus identity. Algebraicity is now discharged by the characteristic polynomial. -/
theorem rational_critical_physical (hd:0<d) (A:Matrix (Fin d) (Fin d) ℚ) (B:Matrix (Fin d) (Fin d) ℂ)
    (hB:B.IsHermitian) (hmap:B=A.map (algebraMap ℚ ℂ)) (x:Fin d)
    (hE:∀ i,hB.eigenvalues i≠0)
    (hv:0<variance (physicalWeights B hB x) (fun j=>Real.log |hB.eigenvalues j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ):
    Tendsto (fun n=>letI : DecidableEq (Fin n) := Classical.decEq _;
      avg (fun t=>(Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B)
        (c n*t) (fun _=>x) (fun _=>x)):ℂ))
        (criticalClock (physicalWeights B hB x) hB.eigenvalues c s n))
    atTop (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal^2:ℝ):ℂ)) :=
  realAlg_critical_physical hd B hB x (rational_matrix_eigenvalues_integral A B hB hmap) hE hv c hc s

#print axioms rational_critical_physical
#print axioms realAlg_critical_return
#print axioms realAlg_critical_physical
#print axioms realAlg_purity_profile
end FractalArithmetic
