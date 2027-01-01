import FractalFiniteInfoEntropyStrongQMI
import FractalArithmeticMatveevT6
import FractalArithmeticVisible
import FractalMutualLimit

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
open FractalEnergyEntropy FractalSignedLattice FractalFourierCube FractalLatticeMoment FractalIIDMoments
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K:Type*} [Field K] [NumberField K] {k:ℕ}

/-- Critical QMI for actual algebraic spectra with quantitative timing
law. The multiplicative rank basis and arithmetic gap are constructed
rather than assumed. -/
theorem algebraic_criticalQMI (hk:0<k) (emb:K→+*ℝ) (aE:Fin k→K)
    (hE:∀ i,aE i≠0) (ν:Measure ℝ) [IsProbabilityMeasure ν] (b:Fin k→ℂ)
    (m σ s C:ℝ) (scale:ℕ→ℝ) (A B:ℕ→ℕ) (η θ α β:ℝ)
    (hσ:0<σ) (hs:∀ n,0<scale n) (hC:0≤C)
    (hα:0<α) (hβ:0<β) (hαβ:α^2+β^2=1) (hη:0<η) (hθ:0<θ)
    (hb:∑ i,Complex.normSq (b i)=1)
    (h0:∑ i,Complex.normSq (b i)*((logMagnitude (emb (aE i))-m)/σ)=0)
    (h1:∑ i,Complex.normSq (b i)*((logMagnitude (emb (aE i))-m)/σ)^2=1)
    (hdepthA:Tendsto A atTop atTop) (hdepthB:Tendsto B atTop atTop)
    (hAB:∀ n,A n+B n=n)
    (hηlim:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η))
    (hθlim:Tendsto (fun n=>(B n:ℝ)/n) atTop (𝓝 θ))
    (hcutA:Tendsto (fun n=>σ*Real.sqrt (A n:ℝ)/scale n) atTop (𝓝 α))
    (hcutB:Tendsto (fun n=>σ*Real.sqrt (B n:ℝ)/scale n) atTop (𝓝 β))
    (hcut:Tendsto (fun n:ℕ=>σ*Real.sqrt (n:ℝ)/scale n) atTop (𝓝 1))
    (hscale:∀ q:ℝ,0<q → ∀ᶠ n:ℕ in atTop,Real.sqrt (Real.sqrt n)≤scale n*q)
    (hsmall:∀ u,‖timingChar ν u-1‖≤C* |u|)
    (hlarge:∀ u,u≠0 → ‖timingChar ν u‖≤C/|u|):
    ∃ (r:ℕ) (v:Fin k→Label r) (L:(Fin r→ℤ)→ₗ[ℤ]ℝ) (j:Fin k),
      0<law b j ∧ v j=0 ∧ Function.Injective (decode L) ∧ Full (law b) v ∧
      (∀ i,law b i≠0 → emb (aE i)=emb (aE j)*decode L (Multiplicative.ofAdd (v i))) ∧
      Tendsto (fun n:ℕ=>observedQMI ν (energy (K:=Fin (A n)) (emb∘aE))
        (energy (K:=Fin (B n)) (emb∘aE)) (wordAmp b) (wordAmp b)
        (wordCritClock m s scale n)/Real.log n) atTop
        (𝓝 ((r:ℝ)/2*((stdGauss:Measure ℝ).real (Ioi (-s))))) := by
  letI:Nonempty (Fin k):=⟨⟨0,hk⟩⟩
  have hne:∀ i,(emb∘aE) i≠0:=fun i h=>hE i (emb.injective (h.trans (map_zero emb).symm))
  obtain ⟨r,v,L,j,hj,hz,hl,hf,hv⟩:=log_basis (law b) (emb∘aE) (fun _=>Complex.normSq_nonneg _) hb (fun i _=>hne i)
  have hi:=decode_injective L hl
  refine ⟨r,v,L,j,hj,hz,hi,hf,hv,?_⟩
  apply strongWord_criticalQMI ν (emb∘aE) b m σ s C (gapConstant emb aE) scale A B η θ α β hne hσ hs hC
    (gapConstant_nonneg emb aE) hα hβ hαβ hη hθ hb h0 h1 hdepthA hdepthB hAB hηlim hθlim
    hcutA hcutB hcut hscale ?_ hsmall hlarge v hf _ hi _ (hne j) hv
  intro n u w huw
  simpa [energy] using algebraic_relative_gap hk emb aE hE n u w 1 one_pos huw

#print axioms algebraic_criticalQMI
end FractalFiniteInfoEntropy
