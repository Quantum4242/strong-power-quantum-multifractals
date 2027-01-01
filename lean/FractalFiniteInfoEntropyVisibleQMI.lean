import FractalFiniteInfoEntropyCutNorm

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
open FractalEnergyEntropy FractalSignedLattice FractalFourierCube FractalLatticeMoment FractalIIDMoments FractalTimeCLT
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {k:ℕ}

lemma repair_observedQMI (ν:Measure ℝ) [IsProbabilityMeasure ν] (e:Fin k→ℝ)
    (b:Fin k→ℂ) (he:∀ i,b i≠0→e i≠0) (a c:ℕ) (T:ℝ):
    observedQMI ν (energy (K:=Fin a) (repairSpectrum e)) (energy (K:=Fin c) (repairSpectrum e))
      (wordAmp b) (wordAmp b) T =
    observedQMI ν (energy (K:=Fin a) e) (energy (K:=Fin c) e) (wordAmp b) (wordAmp b) T := by
  have hh : timedJoint ν (energy (K:=Fin a) (repairSpectrum e)) (energy (K:=Fin c) (repairSpectrum e))
      (wordAmp b) (wordAmp b) T =
    timedJoint ν (energy (K:=Fin a) e) (energy (K:=Fin c) e) (wordAmp b) (wordAmp b) T := by
    unfold timedJoint
    apply timedDensity_support_congr
    intro u hu
    have hA:wordAmp b u.1≠0:=fun hz=>hu (by simp [productAmp,hz])
    have hB:wordAmp b u.2≠0:=fun hz=>hu (by simp [productAmp,hz])
    unfold productEnergy energy
    rw [repair_word_energy_amp e b he u.1 hA,repair_word_energy_amp e b he u.2 hB]
  unfold observedQMI
  rw [←rootEntropy_charpoly,←rootEntropy_charpoly,←rootEntropy_charpoly,
    ←rootEntropy_charpoly,←rootEntropy_charpoly,←rootEntropy_charpoly,hh]

lemma negLog_variance (p e:Fin k→ℝ) :
    variance p (fun i=>logMagnitude (e i))=variance p (fun i=>Real.log |e i|):=by
  unfold FractalIIDMoments.variance mean logMagnitude
  simp_rw [mul_neg,Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma negLog_mean (p e:Fin k→ℝ) :
    mean p (fun i=>logMagnitude (e i))= -mean p (fun i=>Real.log |e i|):=by
  simp [mean,logMagnitude,mul_neg,Finset.sum_neg_distrib]

/-- Actual algebraic visible spectrum, macroscopic cuts, and the physical
critical clock (unit energy normalization). The rank and factorization
data are independent of clock choice. -/
theorem visible_realAlg_criticalQMI (hk:0<k) (e:Fin k→ℝ) (he:∀ i,IsIntegral ℚ (e i))
    (b:Fin k→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hE:∀ i,b i≠0→e i≠0)
    (hvar:0<variance (law b) (fun j=>Real.log |e j|))
    (A B:ℕ→ℕ) (η:ℝ) (hη:0<η) (hη1:η<1) (hAB:∀ n,A n+B n=n)
    (hAr:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η)):
    ∃ (r:ℕ) (v:Fin k→Label r) (L:(Fin r→ℤ)→ₗ[ℤ]ℝ) (j:Fin k),
      0<law b j ∧ v j=0 ∧ Function.Injective (decode L) ∧ Full (law b) v ∧
      (∀ i,law b i≠0 → e i=e j*decode L (Multiplicative.ofAdd (v i))) ∧
      ∀ (ν:Measure ℝ) [IsProbabilityMeasure ν] (s C:ℝ), 0≤C →
      (∀ u,‖timingChar ν u-1‖≤C* |u|) →
      (∀ u,u≠0 → ‖timingChar ν u‖≤C/|u|) →
      Tendsto (fun n:ℕ=>observedQMI ν (energy (K:=Fin (A n)) e)
        (energy (K:=Fin (B n)) e) (wordAmp b) (wordAmp b)
        (criticalClock (law b) e (fun _=>1) s n)/Real.log n) atTop
        (𝓝 ((r:ℝ)/2*((stdGauss:Measure ℝ).real (Ioi (-s))))) := by
  letI:Nonempty (Fin k):=⟨⟨0,hk⟩⟩
  let f:=repairSpectrum e
  have hf:∀ i,f i≠0:=repairSpectrum_ne_zero e
  have hsupp:∀ i,law b i≠0→e i≠0:=fun i hi=>hE i (fun h=>hi (by simp [law,h]))
  obtain ⟨r,v,L,j,hj,hz,hl,hfull,hv⟩:=log_basis (law b) e (fun _=>Complex.normSq_nonneg _) hb hsupp
  have hi:=decode_injective L hl
  refine ⟨r,v,L,j,hj,hz,hi,hfull,hv,?_⟩
  intro ν inst s C hC hsmall hlarge
  letI:=spectrumField_numberField f (repairSpectrum_integral e he)
  let E:=spectrumEmbedding f ∘ fieldLetter f
  have hEq:E=f:=by funext i; rfl
  let m:=mean (law b) (fun i=>logMagnitude (f i))
  let σ:=Real.sqrt (variance (law b) (fun i=>logMagnitude (f i)))
  have hvarf:0<variance (law b) (fun i=>logMagnitude (f i)):=by
    rw [negLog_variance,repair_log_variance e (law b) hsupp]; exact hvar
  have hσ:0<σ:=Real.sqrt_pos.2 hvarf
  have hm:∑ i,law b i*((logMagnitude (f i)-m)/σ)=0:=by
    simp_rw [←mul_div_assoc,←sum_div]
    change (∑ i,Complex.normSq (b i)*(logMagnitude (f i)-mean (fun i=>Complex.normSq (b i)) (fun i=>logMagnitude (f i))))/σ=0
    rw [centered_mean_zero _ _ hb,zero_div]
  have h1:∑ i,law b i*((logMagnitude (f i)-m)/σ)^2=1:=by
    simp_rw [div_pow,←mul_div_assoc,←sum_div]
    have hσ2:σ^2=variance (law b) (fun i=>logMagnitude (f i)):=Real.sq_sqrt hvarf.le
    rw [hσ2]
    exact div_self hvarf.ne'
  have hfLabel:∀ i,law b i≠0→f i=f j*decode L (Multiplicative.ofAdd (v i)):=by
    intro i h
    simpa [f,repairSpectrum,hsupp i h,hsupp j hj.ne'] using hv i h
  let scale:=positiveCutScale σ
  let θ:=1-η
  have hθ:0<θ:=sub_pos.mpr hη1
  have hBr:=complement_ratio A B hAB η hAr
  have hgab:Real.sqrt η^2+Real.sqrt θ^2=1:=by rw [Real.sq_sqrt hη.le,Real.sq_sqrt hθ.le]; simp [θ]
  have hgap:∀ n (u w:Fin n→Fin k),energy f u≠energy f w→
    gamma (gapConstant (spectrumEmbedding f) (fieldLetter f)) n*max |energy f u| |energy f w|≤|energy f u-energy f w|:=by
    intro n u w huw
    have H:=algebraic_relative_gap hk (spectrumEmbedding f) (fieldLetter f)
      (fieldLetter_nonzero f hf) n u w 1 one_pos huw
    simpa only [one_mul,show ∀ i,(spectrumEmbedding f) (fieldLetter f i)=f i from fun i=>congrFun hEq i,energy] using H
  have H:=strongWord_criticalQMI ν f b m σ s C (gapConstant (spectrumEmbedding f) (fieldLetter f)) scale A B η θ
    (Real.sqrt η) (Real.sqrt θ) hf hσ (positiveCutScale_pos σ hσ) hC
    (gapConstant_nonneg _ _) (Real.sqrt_pos.2 hη) (Real.sqrt_pos.2 hθ) hgab hη hθ hb hm h1
    (depth_tendsto A η hη hAr) (depth_tendsto B θ hθ hBr) hAB hAr hBr
    (positiveCutScale_ratio σ hσ A η hAr) (positiveCutScale_ratio σ hσ B θ hBr)
    (by simpa using positiveCutScale_ratio σ hσ id 1 id_ratio)
    (positiveCutScale_margin σ hσ) hgap hsmall hlarge v hfull _ hi _ (hf j) hfLabel
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [repair_observedQMI ν e b hE]
  congr 2
  unfold wordCritClock criticalClock scale positiveCutScale m
  rw [max_eq_left (by exact_mod_cast hn),negLog_mean,show mean (law b) (fun i=>Real.log |f i|)=mean (law b) (fun i=>Real.log |e i|) from mean_support_congr _ _ _ (fun i hi=>by simp [f,repairSpectrum,hsupp i hi])]
  simp only [Real.log_one,sub_zero]
  unfold σ
  rw [negLog_variance,repair_log_variance e (law b) hsupp]
  ring

#print axioms repair_observedQMI
#print axioms visible_realAlg_criticalQMI
end FractalFiniteInfoEntropy
