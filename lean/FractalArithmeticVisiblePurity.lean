import FractalFiniteInfoEntropyVisibleQMI
import FractalArithmeticMatveevGeneral

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology
namespace FractalArithmetic
open FractalFiniteInfo FractalPhysical FractalTimeCLT FractalIIDMoments
open FractalFiniteInfoEntropy FractalDensitySpectrum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {S R:Type*} [Fintype S] [Fintype R]

/-- A zero-amplitude spectral letter affects neither the pure-state
purity nor its mean under a probability timing law. -/
theorem purity_support_congr (E E':S→ℝ) (F F':R→ℝ) (a:S→ℂ) (b:R→ℂ) (T:ℝ)
    (hE:∀ i,a i≠0→E i=E' i) (hF:∀ i,b i≠0→F i=F' i) :
    FractalPurity.purity E F a b T=FractalPurity.purity E' F' a b T := by
  rw [purity_quad,purity_quad]
  apply sum_congr rfl
  intro x hx
  by_cases h1:a x.1.1=0
  · simp [qMass,h1]
  by_cases h2:a x.1.2=0
  · simp [qMass,h2]
  by_cases h3:b x.2.1=0
  · simp [qMass,h3]
  by_cases h4:b x.2.2=0
  · simp [qMass,h4]
  rw [show qGap E F x=qGap E' F' x by
    unfold qGap
    rw [hE _ h1,hE _ h2,hF _ h3,hF _ h4]]

theorem observedPurity_support_congr (ν:Measure ℝ) (E E':S→ℝ) (F F':R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ)
    (hE:∀ i,a i≠0→E i=E' i) (hF:∀ i,b i≠0→F i=F' i) :
    observedPurity ν E F a b T=observedPurity ν E' F' a b T := by
  unfold observedPurity
  exact integral_congr_ae (Eventually.of_forall fun t => purity_support_congr E E' F F' a b _ hE hF)

variable {d:ℕ}
lemma repair_observedPurity (ν:Measure ℝ) (e:Fin d→ℝ)
    (b:Fin d→ℂ) (he:∀ i,b i≠0→e i≠0) (a c:ℕ) (T:ℝ):
    observedPurity ν (energy (K:=Fin a) (repairSpectrum e)) (energy (K:=Fin c) (repairSpectrum e))
      (wordAmp b) (wordAmp b) T =
    observedPurity ν (energy (K:=Fin a) e) (energy (K:=Fin c) e) (wordAmp b) (wordAmp b) T := by
  apply observedPurity_support_congr
  · exact repair_word_energy_amp e b he
  · exact repair_word_energy_amp e b he

/-- Actual algebraic, visible-spectrum mean purity at the physical
critical clock, for all macroscopic cut fractions and absolutely
continuous probability timing laws. -/
theorem visible_realAlg_critical_purity (hd:0<d) (e:Fin d→ℝ)
    (he:∀ i,IsIntegral ℚ (e i)) (b:Fin d→ℂ)
    (hb:∑ i,Complex.normSq (b i)=1) (hE:∀ i,b i≠0→e i≠0)
    (hvar:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |e j|))
    (A B:ℕ→ℕ) (η:ℝ) (hη:0<η) (hη1:η<1) (hAB:∀ n,A n+B n=n)
    (hAr:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η))
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume) (z:ℝ) :
    Tendsto (fun n=>observedPurity ν (energy (K:=Fin (A n)) e)
      (energy (K:=Fin (B n)) e) (wordAmp b) (wordAmp b)
      (criticalClock (fun i=>Complex.normSq (b i)) e (fun _=>1) z n)) atTop
      (𝓝 (survival (sumMinLaw (scaledProb stdGauss (Real.sqrt η))
        (scaledProb stdGauss (Real.sqrt (1-η)))) z:ℂ)) := by
  let p:=fun i=>Complex.normSq (b i)
  let f:=repairSpectrum e
  have hf:∀ i,f i≠0:=repairSpectrum_ne_zero e
  have hsupp:∀ i,p i≠0→e i≠0:=fun i hi=>hE i (fun h=>hi (by simp [p,h]))
  let m:=mean p (fun i=>logMagnitude (f i))
  let σ:=Real.sqrt (variance p (fun i=>logMagnitude (f i)))
  have hvarf:0<variance p (fun i=>logMagnitude (f i)):=by
    rw [negLog_variance,repair_log_variance e p hsupp]; exact hvar
  have hσ:0<σ:=Real.sqrt_pos.2 hvarf
  have hm:∑ i,p i*((logMagnitude (f i)-m)/σ)=0:=by
    simp_rw [←mul_div_assoc,←sum_div]
    change (∑ i,Complex.normSq (b i)*(logMagnitude (f i)-mean (fun i=>Complex.normSq (b i)) (fun i=>logMagnitude (f i))))/σ=0
    rw [centered_mean_zero _ _ hb,zero_div]
  have h1:∑ i,p i*((logMagnitude (f i)-m)/σ)^2=1:=by
    simp_rw [div_pow,←mul_div_assoc,←sum_div]
    have hσ2:σ^2=variance p (fun i=>logMagnitude (f i)):=Real.sq_sqrt hvarf.le
    rw [hσ2]
    exact div_self hvarf.ne'
  let scale:=positiveCutScale σ
  let θ:=1-η
  have hθ:0<θ:=sub_pos.mpr hη1
  have hBr:=complement_ratio A B hAB η hAr
  have hscale:Tendsto scale atTop atTop:=by
    unfold scale positiveCutScale
    apply ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [max_eq_left (by exact_mod_cast hn)]
    rfl
  have H:=realAlg_purity_profile hd f (repairSpectrum_integral e he) hf ν hac b m σ scale A B
    (Real.sqrt η) (Real.sqrt θ) z (Real.sqrt_pos.2 hθ).ne' hσ (positiveCutScale_pos σ hσ) hb hm h1
    (by rw [←negLog_variance]; exact hvarf) (depth_tendsto A η hη hAr) (depth_tendsto B θ hθ hBr)
    (positiveCutScale_ratio σ hσ A η hAr) (positiveCutScale_ratio σ hσ B θ hBr) hscale
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [repair_observedPurity ν e b hE]
  congr 1
  unfold criticalClock scale positiveCutScale m
  rw [max_eq_left (by exact_mod_cast hn),negLog_mean,
    show mean p (fun i=>Real.log |f i|)=mean p (fun i=>Real.log |e i|) from
      mean_support_congr _ _ _ (fun i hi=>by simp [f,repairSpectrum,hsupp i hi])]
  simp only [Real.log_one,sub_zero]
  unfold σ
  rw [negLog_variance,repair_log_variance e p hsupp]
  have hsum:(A n:ℝ)+(B n:ℝ)=n:=by exact_mod_cast hAB n
  congr 1
  rw [←add_mul,hsum]
  dsimp only [p]
  ring

#print axioms purity_support_congr
#print axioms observedPurity_support_congr
#print axioms visible_realAlg_critical_purity
end FractalArithmetic
