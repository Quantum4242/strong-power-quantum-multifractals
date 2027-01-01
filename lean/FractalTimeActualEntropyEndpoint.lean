import FractalTimeActualEntropyRate
import FractalTimeHybridEmpirical
import FractalTimeSpatialEndpoint

/-! Final application of the algebraic physical L1 error theorem to both
the empirical law and the per-site position Shannon entropy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalIIDMoments FractalEntropyFinite FractalHaar FractalEmpirical
open FractalFiniteInfoEntropy FractalProduct FractalArithmetic FractalDensitySpectrum
variable {d:ℕ}

theorem actual_AC_hybrid_l1 (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ) (hU:Uᴴ*U=1)
    (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume) :
    Tendsto (fun n=>∑ y:Fin n→Fin d,|actualACWord U x E c s ν n y-hybridPosition U x E c s n y|)
      atTop (𝓝 0) := by
  let g:ℝ→ℝ:=fun t=>(ν.rnDeriv volume t).toReal
  have hg : ∫ t,g t=1 := by
    simpa [g] using (integral_toReal_rnDeriv_mul (f:=fun _ : ℝ => (1:ℝ)) hac)
  have herr:=critical_grouped_error_ac_algebraic hd U hU x E hAlg (fun i _=>hE i) hu hv c hc s ν hac
  apply squeeze_zero' _ _ herr
  · exact Eventually.of_forall fun n=>sum_nonneg fun y _=>abs_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply sum_le_sum
    intro y _
    show _ ≤ ‖criticalGroupedWindow U x E c s g n y-criticalGroupedHybrid U x E c s g n y‖
    rw [criticalGroupedHybrid_eq U x E c s hc g hg n hn y,groupedWindow_as_density,
      weightedDensity_rnDensity ν hac]
    exact Complex.abs_re_le_norm _

theorem actual_AC_shannon_rate (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ) (hU:Uᴴ*U=1)
    (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    Tendsto (fun n=>entropy (actualACWord U x E c s ν n)/(n:ℝ)) atTop
      (𝓝 ((1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*∫ g,entropy (phaseProb U x E g) ∂μ E)) :=
  actual_AC_shannon_rate_of_l1 U hU x E hE hu hv c hc s ν
    (actual_AC_hybrid_l1 hd U hU x E hAlg hE hu hv c hc s ν hac)

theorem actual_AC_empirical_weak_limit (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ) (hU:Uᴴ*U=1)
    (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (F:((Fin d)→ℝ)→ℝ) (hF:Continuous F):
    Tendsto (empiricalTest (actualACWord U x E c s ν) F) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal*F (initialFrequency x)+
        (1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*∫ g,F (phaseProb U x E g) ∂μ E)) :=
  actual_empirical_weak_limit_of_l1 U hU x E hu hv hE c hc s F hF (actualACWord U x E c s ν)
    (actual_AC_hybrid_l1 hd U hU x E hAlg hE hu hv c hc s ν hac)

#print axioms actual_AC_hybrid_l1
#print axioms actual_AC_shannon_rate
#print axioms actual_AC_empirical_weak_limit
end FractalTimeGrouping
