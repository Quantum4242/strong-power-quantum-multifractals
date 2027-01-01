import FractalFiniteInfoEntropyACQMI

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
open FractalEnergyEntropy FractalSignedLattice FractalFourierCube FractalLatticeMoment FractalIIDMoments FractalTimeCLT
set_option backward.isDefEq.respectTransparency false
variable {S R:Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

lemma timedJoint_scale (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (c T:ℝ):
    timedJoint ν (fun i=>c*E i) F a b T=timedJoint ν E F a b (c*T):=by
  ext i j
  unfold timedJoint
  rw [timedDensity_entry,timedDensity_entry]
  congr 2
  unfold productEnergy
  ring

lemma observedQMI_scale (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (c T:ℝ):
    observedQMI ν (fun i=>c*E i) F a b T=observedQMI ν E F a b (c*T):=by
  unfold observedQMI
  simp_rw [←rootEntropy_charpoly,timedJoint_scale]

variable {k:ℕ}

lemma criticalClock_scale_cancel (p e:Fin k→ℝ) (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (n:ℕ):
    c n*criticalClock p e c s n=criticalClock p e (fun _=>1) s n:=by
  unfold criticalClock
  rw [Real.exp_sub,Real.exp_log (hc n)]
  simp only [Real.log_one,sub_zero]
  field_simp [(hc n).ne']

/-- The arbitrary positive energy normalization in the physical clock
cancels exactly, including the logarithmic entropy and QMI limit. -/
theorem visible_realAlg_ac_normalizedQMI (hk:0<k) (e:Fin k→ℝ) (he:∀ i,IsIntegral ℚ (e i))
    (b:Fin k→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hE:∀ i,b i≠0→e i≠0)
    (hvar:0<variance (law b) (fun j=>Real.log |e j|))
    (A B:ℕ→ℕ) (η:ℝ) (hη:0<η) (hη1:η<1) (hAB:∀ n,A n+B n=n)
    (hAr:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η)):
    ∃ (r:ℕ) (v:Fin k→Label r) (L:(Fin r→ℤ)→ₗ[ℤ]ℝ) (j:Fin k),
      0<law b j ∧ v j=0 ∧ Function.Injective (decode L) ∧ Full (law b) v ∧
      (∀ i,law b i≠0 → e i=e j*decode L (Multiplicative.ofAdd (v i))) ∧
      ∀ (ν:ProbabilityMeasure ℝ), (ν:Measure ℝ) ≪ volume → ∀ (s:ℝ) (c:ℕ→ℝ), (∀ n,0<c n) →
      Tendsto (fun n:ℕ=>observedQMI (ν:Measure ℝ) (fun u:Fin (A n)→Fin k=>c n*energy e u)
        (energy (K:=Fin (B n)) e) (wordAmp b) (wordAmp b)
        (criticalClock (law b) e c s n)/Real.log n) atTop
        (𝓝 ((r:ℝ)/2*((stdGauss:Measure ℝ).real (Ioi (-s))))) := by
  obtain ⟨r,v,L,j,hj,hz,hi,hfull,hv,H⟩:=visible_realAlg_ac_criticalQMI hk e he b hb hE hvar A B η hη hη1 hAB hAr
  refine ⟨r,v,L,j,hj,hz,hi,hfull,hv,?_⟩
  intro ν hac s c hc
  apply (H ν hac s).congr
  intro n
  unfold wordQMIlog
  rw [observedQMI_scale,criticalClock_scale_cancel _ _ _ hc]

#print axioms visible_realAlg_ac_normalizedQMI
end FractalFiniteInfoEntropy
