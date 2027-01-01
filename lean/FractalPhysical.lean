import FractalProduct
import FractalCesaro
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! End-to-end Cesàro collision formula on the actual product adjacency.
The ordinary strong-product adjacency is proved entrywise. No nonzero
spectral restrictions: all zero-product terms are kept coherent. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalPhysical
open FractalProduct FractalCesaro
variable {K V:Type*} [Fintype K] [Fintype V] [DecidableEq V]

def strongGraph (G:SimpleGraph V) : SimpleGraph (K→V) where
  Adj x y := x≠y ∧ ∀ i, x i=y i ∨ G.Adj (x i) (y i)
  symm := by
    constructor
    intro x y h
    exact ⟨Ne.symm h.1,fun i => (h.2 i).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  loopless := by constructor; intro x h; exact h.1 rfl

theorem strongGraph_adj (G:SimpleGraph V) [DecidableRel G.Adj] :
    (strongGraph (K:=K) G).adjMatrix ℂ =
      strongAdj (K:=K) (1 + G.adjMatrix ℂ) := by
  classical
  ext x y
  have hentry (i:K) :
      ((1:Matrix V V ℂ)+G.adjMatrix ℂ) (x i) (y i) =
      if x i=y i ∨ G.Adj (x i) (y i) then 1 else 0 := by
    by_cases h:x i=y i
    · simp [Matrix.add_apply,SimpleGraph.adjMatrix,Matrix.one_apply,h]
    · simp [Matrix.add_apply,SimpleGraph.adjMatrix,Matrix.one_apply,h]
  by_cases he:x=y
  · subst y
    simp [strongGraph,strongAdj,tensor,SimpleGraph.adjMatrix,Matrix.one_apply]
  · have hp : (∏ i, ((1:Matrix V V ℂ)+G.adjMatrix ℂ) (x i) (y i)) =
        if ∀ i, x i=y i ∨ G.Adj (x i) (y i) then 1 else 0 := by
      by_cases hc:∀ i, x i=y i ∨ G.Adj (x i) (y i)
      · simp [hentry,hc]
      · push_neg at hc
        obtain ⟨i,hi⟩ := hc
        rw [if_neg (fun h => (h i).elim hi.1 hi.2)]
        exact Finset.prod_eq_zero (mem_univ i) (by simp [hentry,hi])
    simp [strongGraph,strongAdj,tensor,SimpleGraph.adjMatrix,Matrix.one_apply,he]
    simpa [Matrix.add_apply,SimpleGraph.adjMatrix,Matrix.one_apply] using hp.symm

def energy (lam:V→ℝ) (a:K→V) : ℝ := ∏ i,lam (a i)
def ampCoeff (U:(Matrix V V ℂ)ˣ) (x y a:K→V) : ℂ :=
  ∏ i, (U:Matrix V V ℂ) (x i) (a i) * (↑U⁻¹:Matrix V V ℂ) (a i) (y i)

theorem physical_amp (B:Matrix V V ℂ) (U:(Matrix V V ℂ)ˣ) (lam:V→ℝ)
    (hB:B=(U:Matrix V V ℂ)*Matrix.diagonal (fun a => (lam a:ℂ))*(↑U⁻¹:Matrix V V ℂ))
    (t:ℝ) (x y:K→V) :
    CyclePilotMatrix.evolution (strongAdj B) t x y =
      amplitude (fun a => energy lam a-1) (ampCoeff U x y) t := by
  rw [actual_strong_evolution B U (fun a => (lam a:ℂ)) hB]
  unfold amplitude ampCoeff phase energy
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.prod_mul_distrib]
  push_cast
  rw [show Complex.I * (t:ℂ) * ((∏ i, (lam (a i):ℂ))-1) =
    Complex.I * ((∏ i, (lam (a i):ℂ))-1) * (t:ℂ) by ring]
  ring

def dephased (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (x y:K→V) : ℂ :=
  ∑ a:K→V, ∑ b:K→V, if energy lam a=energy lam b then
    ampCoeff U x y a * conj (ampCoeff U x y b) else 0

/-- Conditional only on an actual diagonalization of the base, as in the
previous certified finite-matrix spectral framework. -/
theorem actual_strong_cesaro (B:Matrix V V ℂ) (U:(Matrix V V ℂ)ˣ) (lam:V→ℝ)
    (hB:B=(U:Matrix V V ℂ)*Matrix.diagonal (fun a => (lam a:ℂ))*(↑U⁻¹:Matrix V V ℂ))
    (x y:K→V) :
    Tendsto (fun T:ℝ => avg (fun t =>
      (Complex.normSq (CyclePilotMatrix.evolution (strongAdj B) t x y):ℂ)) T)
      atTop (𝓝 (dephased lam U x y)) := by
  simp_rw [physical_amp B U lam hB]
  simpa [dephased,coeff,sub_left_inj] using cesaro_limit
    (fun a:K→V => energy lam a-1) (ampCoeff U x y)

/-- End-to-end physical C4 strong powers, every finite number of slots. -/
theorem C4_strong_cesaro (x y:K→Fin 4) :
    Tendsto (fun T:ℝ => avg (fun t =>
      (Complex.normSq (CyclePilotMatrix.evolution
        (strongAdj (1+CyclePilotMatrix.cycle4Adj)) t x y):ℂ)) T)
        atTop (𝓝 (dephased (fun j:Fin 4 => (![3,1,1,-1]:Fin 4→ℝ) j)
          CyclePilotMatrix.basis4 x y)) := by
  apply actual_strong_cesaro
  rw [CyclePilotMatrix.spectrum4]
  ext i j
  change ((1:Matrix (Fin 4) (Fin 4) ℂ)+
    CyclePilotMatrix.eigenBasis4 * Matrix.diagonal CyclePilotMatrix.eigenvalue4 *
      CyclePilotMatrix.inverseBasis4) i j =
    (CyclePilotMatrix.eigenBasis4 * Matrix.diagonal
      (fun a:Fin 4 => (((![3,1,1,-1]:Fin 4→ℝ) a):ℂ)) *
      CyclePilotMatrix.inverseBasis4) i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [CyclePilotMatrix.eigenBasis4,CyclePilotMatrix.inverseBasis4,
      CyclePilotMatrix.eigenvalue4,Fin.sum_univ_succ,Matrix.one_apply]

#print axioms strongGraph_adj
#print axioms physical_amp
#print axioms actual_strong_cesaro
#print axioms C4_strong_cesaro
end FractalPhysical
