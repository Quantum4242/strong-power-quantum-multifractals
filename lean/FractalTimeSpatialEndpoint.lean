import FractalTimeReadoutIdentities
import FractalArithmeticVisible
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalProduct FractalDensitySpectrum FractalWindowKernel FractalArithmetic FractalFiniteInfoEntropy
variable {d:ℕ}

theorem groupedWindow_as_density (U:Matrix (Fin d) (Fin d) ℂ) (x:Fin d) (E:Fin d→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (g:ℝ→ℝ) (n:ℕ) (y:Fin n→Fin d):
    criticalGroupedWindow U x E c s g n y=
      (tensor (K:=Fin n) U *
      weightedDensity (fun w:Fin n→Fin d=>c n*(∏ k,E (w k))) (wordAmp (fun k=>conj (U x k)))
        (criticalClock (fun k=>Complex.normSq (U x k)) E c s n) g *
      (tensor (K:=Fin n) U)ᴴ) y y := by
  rw [criticalGroupedWindow_entry]
  rfl

theorem groupedHybrid_as_density (U:Matrix (Fin d) (Fin d) ℂ) (x:Fin d) (E:Fin d→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (g:ℝ→ℝ) (hc:∀ n,0<c n) (n:ℕ) (y:Fin n→Fin d):
    criticalGroupedHybrid U x E c s g n y=
      (tensor (K:=Fin n) U *
      weightedHybridDensity (fun w:Fin n→Fin d=>c n*(∏ k,E (w k))) (wordAmp (fun k=>conj (U x k)))
        (fun w=>criticalClock (fun k=>Complex.normSq (U x k)) E c s n*|c n*(∏ k,E (w k))|≤Real.exp (-Real.sqrt (Real.sqrt n)))
        (fun w=>Real.exp (Real.sqrt (Real.sqrt n))≤criticalClock (fun k=>Complex.normSq (U x k)) E c s n*|c n*(∏ k,E (w k))|) g *
      (tensor (K:=Fin n) U)ᴴ) y y := by
  rw [criticalGroupedHybrid_entry U x E c s g n (hc n)]
  rfl

theorem dephasedDensity_scale_word (U:Matrix (Fin d) (Fin d) ℂ) (x:Fin d) (E:Fin d→ℝ) (c:ℕ→ℝ) (hc:∀ n,0<c n) (n:ℕ):
    dephaseDensity (fun w:Fin n→Fin d=>c n*(∏ k,E (w k))) (wordAmp (fun k=>conj (U x k))) =
      dephaseDensity (fun w:Fin n→Fin d=>∏ k,E (w k)) (wordAmp (fun k=>conj (U x k))) := by
  ext i j
  simp only [dephaseDensity]
  have he : (c n*(∏ k,E (i k))=c n*(∏ k,E (j k))) ↔ (∏ k,E (i k))=(∏ k,E (j k)) := by
    exact ⟨mul_left_cancel₀ (hc n).ne', fun h=>by rw [h]⟩
  simp [he]

def rawACError (U:Matrix (Fin d) (Fin d) ℂ) (x:Fin d) (E:Fin d→ℝ)
    (c:ℕ→ℝ) (s:ℝ) (ν:Measure ℝ) (n:ℕ):ℝ :=
  let b : Fin d→ℂ:=fun i=>conj (U x i)
  let T:=criticalClock (fun i=>Complex.normSq (b i)) E c s n
  let r:=Real.sqrt (Real.sqrt (n:ℝ))
  let W:=tensor (K:=Fin n) U
  let e: (Fin n→Fin d)→ℝ:=fun w=>c n*(∏ i,E (w i))
  ∑ y,‖(W*timedDensity ν e (wordAmp b) T*Wᴴ) y y-
    (W*hybridDensity e (wordAmp b) (fun w=>T*|e w|≤Real.exp (-r)) (fun w=>Real.exp r≤T*|e w|)*Wᴴ) y y‖

theorem rawACError_limit (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ)
    (hU:Uᴴ*U=1) (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,U x i≠0→E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume) :
    Tendsto (rawACError U x E c s ν) atTop (𝓝 0) := by
  let b : Fin d→ℂ := fun i=>conj (U x i)
  have hb : ∑ i,Complex.normSq (b i)=1 := by simpa only [b,Complex.normSq_conj] using hu
  have hbE : ∀ i,b i≠0→E i≠0 := by intro i hi; exact hE i (fun hh=>hi (by simp [b,hh]))
  have hbv : 0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |E j|) := by
    simpa only [b,Complex.normSq_conj] using hv
  let W : (n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ := fun n=>tensor (K:=Fin n) U
  have hW : ∀ n,(W n)ᴴ*W n=1 := by
    intro n
    dsimp [W]
    have hh:=tensor_isometry (K:=Fin n) U hU
    have hf : @Pi.instFintype (Fin n) (fun _=>Fin d) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→Fin d)):=Subsingleton.elim _ _
    rw [hf] at hh
    exact hh
  exact visible_realAlg_ac_physical_limit hd E hAlg b hb hbE hbv c hc s W hW ν hac

theorem grouped_error_raw_eq (U:Matrix (Fin d) (Fin d) ℂ) (x:Fin d) (E:Fin d→ℝ)
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume) (n:ℕ):
    let g:ℝ→ℝ:=fun t=>(ν.rnDeriv volume t).toReal
    (∑ y:Fin n→Fin d,‖criticalGroupedWindow U x E c s g n y-criticalGroupedHybrid U x E c s g n y‖)
      = rawACError U x E c s ν n := by
  dsimp only [rawACError]
  apply sum_congr rfl
  intro y hy
  rw [groupedWindow_as_density,groupedHybrid_as_density U x E c s _ hc]
  rw [weightedDensity_rnDensity ν hac,weightedHybridDensity_rnDensity ν hac]
  have hp : (fun i:Fin d=>Complex.normSq (conj (U x i))) = (fun i:Fin d=>Complex.normSq (U x i)) := by
    funext i
    exact Complex.normSq_conj _
  rw [hp]

theorem critical_grouped_error_ac_algebraic (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ)
    (hU:Uᴴ*U=1) (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,U x i≠0→E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume) :
    let g:ℝ→ℝ:=fun t=>(ν.rnDeriv volume t).toReal
    Tendsto (fun n=>∑ y:Fin n→Fin d,‖criticalGroupedWindow U x E c s g n y-
      criticalGroupedHybrid U x E c s g n y‖) atTop (𝓝 0) := by
  exact (rawACError_limit hd U hU x E hAlg hE hu hv c hc s ν hac).congr (fun n=>(grouped_error_raw_eq U x E c hc s ν hac n).symm)

theorem realAlg_ac_spatial_tv (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ)
    (hU:Uᴴ*U=1) (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,U x i≠0→E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    Tendsto (fun n=> (∑ y:Fin n→Fin d,abs (
      ((tensor (K:=Fin n) U * timedDensity ν (fun w:Fin n→Fin d=>c n*(∏ k,E (w k)))
       (wordAmp (fun k=>conj (U x k))) (criticalClock (fun k=>Complex.normSq (U x k)) E c s n)
       *(tensor (K:=Fin n) U)ᴴ) y y).re -
      ((tensor (K:=Fin n) U * dephaseDensity (fun w:Fin n→Fin d=>c n*(∏ k,E (w k)))
       (wordAmp (fun k=>conj (U x k))) *(tensor (K:=Fin n) U)ᴴ) y y).re))/2)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
  let g:ℝ→ℝ:=fun t=>(ν.rnDeriv volume t).toReal
  have hg:Integrable g:=rnDensity_integrable ν hac
  have hg1 : ∫ t,g t=1:=by
    simpa [g] using (integral_toReal_rnDeriv_mul (f:=fun _ : ℝ => (1:ℝ)) hac)
  have herr:=critical_grouped_error_ac_algebraic hd U hU x E hAlg hE hu hv c hc s ν hac
  have ht:=critical_grouped_window_spatial_tv U hU x E c s hu hv hc hE g hg1 herr
  apply ht.congr
  intro n
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [groupedWindow_as_density,weightedDensity_rnDensity ν hac]
  have hh:=congrArg Complex.re (dephasedPosition_entry U x E n y)
  simp only [Complex.ofReal_re] at hh
  rw [hh,dephasedDensity_scale_word U x E c hc n]

#print axioms rawACError_limit
#print axioms grouped_error_raw_eq
#print axioms groupedWindow_as_density
#print axioms groupedHybrid_as_density
#print axioms dephasedDensity_scale_word
#print axioms critical_grouped_error_ac_algebraic
#print axioms realAlg_ac_spatial_tv
end FractalTimeGrouping
