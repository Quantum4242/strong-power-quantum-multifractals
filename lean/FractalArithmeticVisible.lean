import FractalArithmeticWeightedAC
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate Matrix
namespace FractalArithmetic
open FractalTimeGrouping FractalFiniteInfo FractalFiniteInfoEntropy FractalCesaro FractalWindowKernel FractalTimeCLT FractalIIDMoments FractalEmpirical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

/-- Invisible zero eigenvalues may be given the nonzero placeholder 1.
This changes no populated spectral word or observation. -/
def repairSpectrum {V:Type*} (e:V→ℝ) (i:V):ℝ := if e i=0 then 1 else e i

theorem repairSpectrum_ne_zero {V:Type*} (e:V→ℝ) (i:V):repairSpectrum e i≠0:=by
  unfold repairSpectrum
  split_ifs <;> simp_all

theorem repairSpectrum_integral {V:Type*} (e:V→ℝ) (he:∀ i,IsIntegral ℚ (e i)) (i:V):
    IsIntegral ℚ (repairSpectrum e i) := by unfold repairSpectrum; split_ifs; exact isIntegral_one; exact he i

section Support
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem mean_support_congr (p f g:V→ℝ) (h:∀ i,p i≠0→f i=g i):
    mean p f=mean p g := by
  unfold mean
  apply sum_congr rfl
  intro i hi
  by_cases hp:p i=0
  · simp [hp]
  · rw [h i hp]

theorem variance_support_congr (p f g:V→ℝ) (h:∀ i,p i≠0→f i=g i):
    variance p f=variance p g := by
  unfold FractalIIDMoments.variance
  rw [mean_support_congr p f g h]
  apply sum_congr rfl
  intro i hi
  by_cases hp:p i=0
  · simp [hp]
  · rw [h i hp]

theorem repair_log_variance (e p:V→ℝ) (he:∀ i,p i≠0→e i≠0):
    variance p (fun i=>Real.log |repairSpectrum e i|)=variance p (fun i=>Real.log |e i|) :=
  variance_support_congr _ _ _ (fun i hi=>by simp [repairSpectrum,he i hi])

theorem repair_criticalClock (e p:V→ℝ) (he:∀ i,p i≠0→e i≠0) (c:ℕ→ℝ) (s:ℝ):
    criticalClock p (repairSpectrum e) c s=criticalClock p e c s := by
  funext n
  unfold criticalClock
  rw [repair_log_variance e p he,mean_support_congr p (fun i=>Real.log |repairSpectrum e i|)
      (fun i=>Real.log |e i|) (fun i hi=>by simp [repairSpectrum,he i hi])]

theorem repair_word_energy (e p:V→ℝ) (he:∀ i,p i≠0→e i≠0)
    {n:ℕ} (w:Fin n→V) (hw:prob p w≠0) :
    (∏ i,repairSpectrum e (w i))=∏ i,e (w i) := by
  apply prod_congr rfl
  intro i hi
  have h:=Finset.prod_ne_zero_iff.mp hw i hi
  simp [repairSpectrum,he (w i) h]

theorem repair_word_energy_amp (e:V→ℝ) (b:V→ℂ) (he:∀ i,b i≠0→e i≠0)
    {n:ℕ} (w:Fin n→V) (hw:wordAmp b w≠0) :
    (∏ i,repairSpectrum e (w i))=∏ i,e (w i) := by
  apply prod_congr rfl
  intro i hi
  have h:=Finset.prod_ne_zero_iff.mp hw i hi
  simp [repairSpectrum,he (w i) h]

theorem timedDensity_support_congr {S:Type*} [Fintype S] [DecidableEq S]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (E F:S→ℝ) (a:S→ℂ) (T:ℝ)
    (he:∀ i,a i≠0→E i=F i):
    timedDensity ν E a T=timedDensity ν F a T := by
  ext i j
  rw [timedDensity_entry,timedDensity_entry]
  by_cases hi:a i=0
  · simp [hi]
  by_cases hj:a j=0
  · simp [hj]
  rw [he i hi,he j hj]

theorem hybridDensity_support_congr {S:Type*} [Fintype S] [DecidableEq S]
    (E F:S→ℝ) (a:S→ℂ) (T u v:ℝ) (he:∀ i,a i≠0→E i=F i):
    hybridDensity E a (fun k=>T*|E k|≤u) (fun k=>v≤T*|E k|)=
    hybridDensity F a (fun k=>T*|F k|≤u) (fun k=>v≤T*|F k|) := by
  ext i j
  unfold hybridDensity
  by_cases hi:a i=0
  · split_ifs <;> simp [hi]
  by_cases hj:a j=0
  · split_ifs <;> simp [hj]
  simp only [he i hi,he j hj]

theorem repair_scalarReturn (e p:V→ℝ) (he:∀ i,p i≠0→e i≠0)
    (n:ℕ) (c T:ℝ):
    scalarReturn (prob p) (fun w:Fin n→V=>c*(∏ i,repairSpectrum e (w i))) T=
    scalarReturn (prob p) (fun w:Fin n→V=>c*(∏ i,e (w i))) T := by
  unfold scalarReturn
  apply congrArg (fun f:ℝ→ℂ=>avg f T)
  funext t
  apply congrArg (fun z:ℂ=>(Complex.normSq z:ℂ))
  unfold amplitude
  apply sum_congr rfl
  intro w hw
  by_cases hp:prob p w=0
  · simp [hp]
  · dsimp only
    rw [repair_word_energy e p he w hp]

end Support

variable {d:ℕ}
theorem visible_realAlg_critical_return (hd:0<d) (e:Fin d→ℝ) (he:∀ i,IsIntegral ℚ (e i))
    (p:Fin d→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hE:∀ i,p i≠0→e i≠0)
    (hv:0<variance p (fun j=>Real.log |e j|)) (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ):
    Tendsto (fun n=>scalarReturn (prob p) (fun w:Fin n→Fin d=>c n*(∏ i,e (w i)))
       (criticalClock p e c s n)) atTop (𝓝 (((ProbabilityTheory.gaussianReal 0 1 (Set.Iic (-s))).toReal^2:ℝ):ℂ)) := by
  have h := realAlg_critical_return hd (repairSpectrum e) (repairSpectrum_integral e he)
    (repairSpectrum_ne_zero e) p hp hs (by rw [repair_log_variance e p hE]; exact hv) c hc s
  apply h.congr'
  filter_upwards [] with n
  rw [repair_scalarReturn e p hE,repair_criticalClock e p hE]

theorem visible_realAlg_ac_physical_limit (hd:0<d) (e:Fin d→ℝ) (he:∀ i,IsIntegral ℚ (e i))
    (b:Fin d→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hE:∀ i,b i≠0→e i≠0)
    (hvar:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |e j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (U:(n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ) (hU:∀ n,(U n)ᴴ*U n=1)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    let p := fun i=>Complex.normSq (b i)
    let T := criticalClock p e c s
    let r := fun n:ℕ=>Real.sqrt (Real.sqrt (n:ℝ))
    Tendsto (fun n=>∑ x,‖(U n*timedDensity ν (fun w:Fin n→Fin d=>c n*(∏ i,e (w i))) (wordAmp b) (T n)*(U n)ᴴ) x x-
      (U n*hybridDensity (fun w:Fin n→Fin d=>c n*(∏ i,e (w i))) (wordAmp b)
        (fun w=>T n*|c n*(∏ i,e (w i))|≤Real.exp (-r n))
        (fun w=>Real.exp (r n)≤T n*|c n*(∏ i,e (w i))|)*(U n)ᴴ) x x‖) atTop (𝓝 0) := by
  let p:=fun i=>Complex.normSq (b i)
  have he':∀ i,p i≠0→e i≠0:=fun i h=>hE i (fun he=>h (by simp [p,he]))
  have h := realAlg_ac_physical_limit hd (repairSpectrum e) (repairSpectrum_integral e he)
    (repairSpectrum_ne_zero e) b hb (by rw [repair_log_variance e p he']; exact hvar) c hc s U hU ν hac
  apply h.congr'
  filter_upwards [] with n
  have hh (w:Fin n→Fin d) (hw:wordAmp b w≠0) : c n*(∏ i,repairSpectrum e (w i))=c n*(∏ i,e (w i)):=by
    rw [repair_word_energy_amp e b hE w hw]
  let T:=criticalClock p e c s n
  let T' := criticalClock p (repairSpectrum e) c s n
  let r := Real.sqrt (Real.sqrt (n:ℝ))
  let E := fun w:Fin n→Fin d=>c n*(∏ i,repairSpectrum e (w i))
  let F := fun w:Fin n→Fin d=>c n*(∏ i,e (w i))
  have hclock:T'=T:=congrFun (repair_criticalClock e p he' c s) n
  change (∑ x,‖(U n*timedDensity ν E (wordAmp b) T'*(U n)ᴴ) x x-
      (U n*hybridDensity E (wordAmp b) (fun w=>T'*|E w|≤Real.exp (-r))
        (fun w=>Real.exp r≤T'*|E w|)*(U n)ᴴ) x x‖) =
    ∑ x,‖(U n*timedDensity ν F (wordAmp b) T*(U n)ᴴ) x x-
      (U n*hybridDensity F (wordAmp b) (fun w=>T*|F w|≤Real.exp (-r))
        (fun w=>Real.exp r≤T*|F w|)*(U n)ᴴ) x x‖
  rw [hclock]
  rw [timedDensity_support_congr ν E F _ T hh,hybridDensity_support_congr E F _ T _ _ hh]

#print axioms repair_criticalClock
#print axioms timedDensity_support_congr
#print axioms hybridDensity_support_congr
#print axioms visible_realAlg_critical_return
#print axioms visible_realAlg_ac_physical_limit
end FractalArithmetic
