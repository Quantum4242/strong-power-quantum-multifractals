import FractalFiniteInfoEntropyClockCommon

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
open FractalEnergyEntropy FractalSignedLattice FractalFourierCube FractalLatticeMoment FractalIIDMoments FractalTimeCLT
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k:ℕ}

/-- Critical mixed quantum mutual information for actual visible real
algebraic spectra, every absolutely continuous probability clock, and
every macroscopic cut. All three entropy coefficients, the Gaussian
law, the rank basis, the arithmetic gap and the clock approximation
are proved by the checked dependencies. -/
theorem visible_realAlg_ac_criticalQMI (hk:0<k) (e:Fin k→ℝ) (he:∀ i,IsIntegral ℚ (e i))
    (b:Fin k→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hE:∀ i,b i≠0→e i≠0)
    (hvar:0<variance (law b) (fun j=>Real.log |e j|))
    (A B:ℕ→ℕ) (η:ℝ) (hη:0<η) (hη1:η<1) (hAB:∀ n,A n+B n=n)
    (hAr:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η)):
    ∃ (r:ℕ) (v:Fin k→Label r) (L:(Fin r→ℤ)→ₗ[ℤ]ℝ) (j:Fin k),
      0<law b j ∧ v j=0 ∧ Function.Injective (decode L) ∧ Full (law b) v ∧
      (∀ i,law b i≠0 → e i=e j*decode L (Multiplicative.ofAdd (v i))) ∧
      ∀ (ν:ProbabilityMeasure ℝ), (ν:Measure ℝ) ≪ volume → ∀ s:ℝ,
      Tendsto (wordQMIlog ν e b A B (criticalClock (law b) e (fun _=>1) s)) atTop
        (𝓝 ((r:ℝ)/2*((stdGauss:Measure ℝ).real (Ioi (-s))))) := by
  letI:Nonempty (Fin k):=⟨⟨0,hk⟩⟩
  obtain ⟨r,v,L,j,hj,hz,hi,hfull,hv,H⟩:=visible_realAlg_criticalQMI hk e he b hb hE hvar A B η hη hη1 hAB hAr
  refine ⟨r,v,L,j,hj,hz,hi,hfull,hv,?_⟩
  intro ν hac s
  apply wordQMIlog_transfer ν e b A B (criticalClock (law b) e (fun _=>1) s)
    (fun n=>by have:=hAB n;omega) (fun n=>by have:=hAB n;omega) hb _
  intro ε hε
  let q:=min ε 1/2
  have hq:0<q:=div_pos (lt_min hε one_pos) (by norm_num)
  have hq1:q<1:=by dsimp [q]; have:=min_le_right ε (1:ℝ); linarith
  have hqε:q≤ε:=by dsimp [q]; have:=min_le_left ε (1:ℝ); linarith
  obtain ⟨g,hg,hfg⟩:=smoothLaw_approx (ν:Measure ℝ) hac (q/2) (by positivity)
  let f:ℝ→ℝ:=fun t=>((ν:Measure ℝ).rnDeriv volume t).toReal
  have hf:Measurable f:=((ν:Measure ℝ).measurable_rnDeriv volume).ennreal_toReal
  obtain ⟨μ,κ,τ,δ,hδ,hδ1,hd,hμ,hτ⟩:=density_commonMass f g hf hg.2.1.continuous.measurable
    (rnDensity_integrable (ν:Measure ℝ) hac) hg.2.2.1 (fun _=>ENNReal.toReal_nonneg) hg.2.2.2.1
    (rnDensity_mass (ν:Measure ℝ) hac) hg.2.2.2.2 q hq hq1 hfg
  have hμ':ν=probBinary μ κ δ hδ hδ1:=Subtype.ext ((rnDensity_law ν hac).symm.trans hμ)
  let νg:ProbabilityMeasure ℝ:=⟨densityLaw g,densityLaw_probability g hg⟩
  have hτ':νg=probBinary μ τ δ hδ hδ1:=Subtype.ext hτ
  obtain ⟨C,hC,hsmall,hlarge⟩:=densityLaw_quantitative g hg
  letI:=densityLaw_probability g hg
  have HL:=H (densityLaw g) s C hC hsmall (fun u hu=>(le_div_iff₀ (abs_pos.mpr hu)).2 (by simpa [mul_comm] using hlarge u))
  change Tendsto (wordQMIlog νg e b A B (criticalClock (law b) e (fun _=>1) s)) atTop _ at HL
  refine ⟨μ,κ,τ,δ,hδ,hδ1,hd.trans_le hqε,hμ',?_⟩
  rw [←hτ']
  exact HL

#print axioms visible_realAlg_ac_criticalQMI
end FractalFiniteInfoEntropy
