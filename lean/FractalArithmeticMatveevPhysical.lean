import FractalArithmeticMatveev
noncomputable section
open Finset Classical Filter ProbabilityTheory NumberField Height
open scoped BigOperators Topology Matrix
namespace FractalArithmetic
open FractalTimeCLT FractalEmpirical FractalIIDMoments
variable {K:Type*} [Field K] [NumberField K] {d:ℕ}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open FractalProduct FractalCesaro in
theorem algebraic_critical_physical (hd:0<d) (σ:K→+*ℝ) (α:Fin d→K) (hα:∀ i,α i≠0)
    (B:Matrix (Fin d) (Fin d) ℂ) (hB:B.IsHermitian) (x:Fin d)
    (hE:hB.eigenvalues=σ∘α)
    (hv:0<variance (physicalWeights B hB x) (fun j=>Real.log |σ (α j)|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ):
    Tendsto (fun n=>letI : DecidableEq (Fin n) := Classical.decEq _;
      avg (fun t=>(Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B)
        (c n*t) (fun _=>x) (fun _=>x)):ℂ))
        (criticalClock (physicalWeights B hB x) (σ∘α) c s n))
    atTop (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal^2:ℝ):ℂ)) := by
  apply (algebraic_critical_return hd σ α hα (physicalWeights B hB x)
    (fun _=>Complex.normSq_nonneg _) (physicalWeights_sum B hB x) hv c hc s).congr'
  filter_upwards [] with n
  -- The theorem proved on the actual strong adjacency uses a classical finite word enumeration.
  letI : DecidableEq (Fin n) := Classical.decEq _
  have h := physical_scalarReturn B hB x (K:=Fin n) (c n)
    (criticalClock (physicalWeights B hB x) (σ∘α) c s n)
  rw [hE] at h
  refine Eq.trans ?_ h.symm
  unfold scalarReturn
  congr 1
  funext t
  apply congrArg (fun z:ℂ=>(Complex.normSq z:ℂ))
  unfold amplitude
  exact Finset.sum_congr (Finset.ext (fun _=>by simp)) (fun _ _=>rfl)

#print axioms algebraic_critical_physical
end FractalArithmetic
