import FractalTimeFullPrefix
import FractalTimeVisibleZeroPhysical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset Classical Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalEmpirical
variable {V:Type*} [Fintype V] [DecidableEq V]

lemma initialDelta_prefix (x:V) (m:ℕ) (a:Fin m→V) (n:ℕ):
    prefixReadout (initialDelta x) m a n=initialDelta x m a := by
  unfold prefixReadout marginalEvent initialDelta
  rw [sum_eq_single (fun _=>x)]
  · simp [Function.comp_def,eq_comm]
  · intro b _ hb
    simp [hb]
  · simp

open FractalPhysical FractalSpectral in
theorem physical_zeroLaw_prefix_limit (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (h0:0<zeroWeight (specBasis B hB) x hB.eigenvalues) (c:ℕ→ℝ) (hc:∀ n,0<c n)
    (ν:ℕ→Measure ℝ) [∀ n,IsProbabilityMeasure (ν n)] (m:ℕ) (a:Fin m→V):
    Tendsto (prefixReadout (fun n y=>∫ t,Complex.normSq (CyclePilotMatrix.evolution (FractalProduct.strongAdj (K:=Fin n) B) (c n*t) y (fun _=>x)) ∂ν n) m a)
      atTop (𝓝 (initialDelta x m a)) := by
  apply prefix_limit_of_l1 _ (initialDelta x)
  · have h : prefixReadout (initialDelta x) m a = fun _=>initialDelta x m a := funext (initialDelta_prefix x m a)
    rw [h]
    exact tendsto_const_nhds
  · exact physical_zeroLaw_l1_limit B hB x h0 c hc ν

#print axioms initialDelta_prefix
#print axioms physical_zeroLaw_prefix_limit
end FractalTimeGrouping

