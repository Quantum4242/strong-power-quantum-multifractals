import FractalTimeEmpiricalWeak
import FractalTimeEmpiricalPrior

/-! Actual fast-sector empirical-frequency weak limit on the common
Haar phase prior; the endpoint is stated for every continuous test. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology ENNReal
namespace FractalTimeGrouping
open FractalTimeCLT FractalIIDMoments FractalHaar FractalEmpirical
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem fast_empirical_weak_limit (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hE:∀ i,E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ)
    (F:(V→ℝ)→ℝ) (hF:Continuous F) :
    Tendsto (empiricalTest (fastWord U x E c s) F) atTop
      (𝓝 ((1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*∫ g,F (phaseProb U x E g) ∂μ E)) := by
  let p:=phaseProb U x E
  let α:=1-(gaussianReal 0 1 (Set.Iic (-s))).toReal
  have hp:Continuous p:=continuous_pi (phaseProb_cont U x E)
  have hα:0≤α:=by
    dsimp [α]
    rw [←gaussian_mass_reflect]
    exact ENNReal.toReal_nonneg
  have hα1:α≤1:=by dsimp [α]; linarith [ENNReal.toReal_nonneg (a:=gaussianReal 0 1 (Set.Iic (-s)))]
  apply empirical_continuous_test_limit (μ E) p hp (phaseProb_nonneg U x E)
    (fun g=>phaseProb_sum U hU x E g hu) (fastWord U x E c s)
    (fastWord_nonneg U x E c s) (fastWord_mass_le U hU x E hu c s)
    α hα hα1
  · intro m a
    dsimp [p,α]
    rw [←actual_time_prior U x E hE m a]
    exact fast_empirical_moment_limit U hU x E hE hu hv c hc s m a
  · exact hF

#print axioms fast_empirical_weak_limit
end FractalTimeGrouping
