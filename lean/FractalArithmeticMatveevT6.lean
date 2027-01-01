import FractalArithmeticMatveev
import FractalArithmeticDepth
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology
namespace FractalArithmetic
open FractalTimeCLT FractalIIDMoments FractalEmpirical FractalFiniteInfo FractalPhysical
variable {K:Type*} [Field K] [NumberField K] {d:ℕ}

/-- The full four-normal profile for real nonzero algebraic spectra:
both relative-gap conditions and collision terms are discharged rather
than assumed. The scale hypotheses are exactly those in the block CLT. -/
theorem algebraic_purity_profile (hd:0<d) (σ:K→+*ℝ) (aE:Fin d→K) (hE:∀ i,aE i≠0)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (b:Fin d→ℂ) (m s:ℝ) (scale:ℕ→ℝ) (a zdepth:ℕ→ℕ)
    (α β z:ℝ) (hβ:β≠0)
    (hs:0<s) (hn:∀ n,0<scale n) (hb:∑ i,Complex.normSq (b i)=1)
    (h0:∑ i,Complex.normSq (b i)*((logMagnitude (σ (aE i))-m)/s)=0)
    (h1:∑ i,Complex.normSq (b i)*((logMagnitude (σ (aE i))-m)/s)^2=1)
    (hv:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |σ (aE j)|))
    (hdepthA:Tendsto a atTop atTop) (hdepthB:Tendsto zdepth atTop atTop)
    (hcutA:Tendsto (fun n=>s*Real.sqrt (a n:ℝ)/scale n) atTop (𝓝 α))
    (hcutB:Tendsto (fun n=>s*Real.sqrt (zdepth n:ℝ)/scale n) atTop (𝓝 β))
    (hscale:Tendsto scale atTop atTop):
    Tendsto (fun n=>observedPurity ν (energy (K:=Fin (a n)) (σ∘aE)) (energy (K:=Fin (zdepth n)) (σ∘aE))
      (wordAmp b) (wordAmp b) (Real.exp ((a n:ℝ)*m+(zdepth n:ℝ)*m+z*scale n))) atTop
      (𝓝 (survival (sumMinLaw (scaledProb stdGauss α) (scaledProb stdGauss β)) z:ℂ)) := by
  let C:=gapConstant σ aE
  have hne:∀ i, (σ∘aE) i≠0:=fun i h=>hE i (σ.injective (h.trans (map_zero σ).symm))
  apply strongWordPurity_profile ν hac (σ∘aE) b m s scale
    (fun n=>gamma C (a n)) (fun n=>gamma C (zdepth n)) a zdepth α β z hβ hne hs hn hb h0 h1
    hdepthA hdepthB hcutA hcutB (fun n=>gamma_pos C (a n)) (fun n=>gamma_pos C (zdepth n)) hscale
  · intro n i j hij
    simpa [energy,C] using algebraic_relative_gap hd σ aE hE (a n) i j 1 one_pos hij
  · intro n i j hij
    simpa [energy,C] using algebraic_relative_gap hd σ aE hE (zdepth n) i j 1 one_pos hij
  · exact gamma_log_error C (gapConstant_nonneg σ aE) a zdepth scale s α β hs hn
      hdepthA hdepthB hscale hcutA hcutB
  · exact (algebraic_word_collision σ aE hE b hb hv).comp hdepthA
  · exact (algebraic_word_collision σ aE hE b hb hv).comp hdepthB

#print axioms algebraic_purity_profile
end FractalArithmetic
