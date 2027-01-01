import FractalFiniteInfoEntropyWordContinuity

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite FractalIIDMoments
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def wordQMIlog (ν:ProbabilityMeasure ℝ) (E:V→ℝ) (b:V→ℂ) (A B:ℕ→ℕ) (T:ℕ→ℝ) (n:ℕ):ℝ:=
  observedQMI (ν:Measure ℝ) (energy (K:=Fin (A n)) E) (energy (K:=Fin (B n)) E)
    (wordAmp b) (wordAmp b) (T n)/Real.log n

def probBinary (μ ν:ProbabilityMeasure ℝ) (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1):ProbabilityMeasure ℝ :=
  ⟨binaryClock (μ:Measure ℝ) (ν:Measure ℝ) δ,binaryClock_prob _ _ δ hδ hδ1⟩

/-- The quantitative-clock limit extends whenever there are probability
clock approximants sharing all but arbitrarily small mass. This uses
the actual grouped continuity, not the exponential word dimension. -/
theorem wordQMIlog_transfer (ν:ProbabilityMeasure ℝ) (E:V→ℝ) (b:V→ℂ)
    (A B:ℕ→ℕ) (T:ℕ→ℝ) (hA:∀ n,A n≤n) (hB:∀ n,B n≤n)
    (hb:∑ i,Complex.normSq (b i)=1) (L:ℝ)
    (happrox:∀ ε:ℝ,0<ε → ∃ (μ κ τ:ProbabilityMeasure ℝ) (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1),
      δ<ε ∧ ν=probBinary μ κ δ hδ hδ1 ∧
      Tendsto (wordQMIlog (probBinary μ τ δ hδ hδ1) E b A B T) atTop (𝓝 L)):
    Tendsto (wordQMIlog ν E b A B T) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C:ℝ:=8*Fintype.card V+1
  have hC:0<C:=by dsimp [C]; positivity
  obtain ⟨μ,κ,τ,δ,hδ,hδ1,hδe,hν,hlim⟩:=happrox (ε/(3*C)) (div_pos hε (by positivity))
  have hδb:8*δ*Fintype.card V<ε/3:=by
    have H:δ*(3*C)<ε:=(lt_div_iff₀ (by positivity)).mp hδe
    dsimp [C] at H
    nlinarith
  have hconst:Tendsto (fun n:ℕ=>3*entropy (binaryWeight δ)/Real.log n) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have H:=wordQMI_commonMass_log (μ:Measure ℝ) (κ:Measure ℝ) (τ:Measure ℝ) δ hδ hδ1 E b hb A B hA hB T
  change ∀ᶠ n in atTop,|wordQMIlog (probBinary μ κ δ hδ hδ1) E b A B T n-
    wordQMIlog (probBinary μ τ δ hδ hδ1) E b A B T n|≤3*entropy (binaryWeight δ)/Real.log n+8*δ*Fintype.card V at H
  rw [←hν] at H
  filter_upwards [H,hconst.eventually (gt_mem_nhds (show 0<ε/3 by positivity)),
    (Metric.tendsto_nhds.mp hlim) (ε/3) (by positivity)] with n hn hc hl
  rw [Real.dist_eq] at hl ⊢
  have htriangle:=abs_add_le (wordQMIlog ν E b A B T n-wordQMIlog (probBinary μ τ δ hδ hδ1) E b A B T n)
    (wordQMIlog (probBinary μ τ δ hδ hδ1) E b A B T n-L)
  rw [sub_add_sub_cancel] at htriangle
  linarith

#print axioms wordQMIlog_transfer
end FractalFiniteInfoEntropy
