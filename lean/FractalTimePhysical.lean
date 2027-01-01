import FractalTimeShell
import FractalInformationBounds
noncomputable section
open Finset Classical MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Interval
namespace FractalTimeGrouping
open FractalCesaro FractalPurity FractalDensitySpectrum FractalWindowKernel
variable {S L X:Type*} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L] [Fintype X]

theorem groupReadout_gram (U:Matrix X S ℂ) (hU:Uᴴ*U=1) (E:S→L) (a:S→ℂ):
    (U*groupMatrix E a)ᴴ*(U*groupMatrix E a)=
      Matrix.diagonal (fun k=>(groupMass E a k:ℂ)) := by
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Uᴴ U _,hU,Matrix.one_mul,groupGram]

theorem groupReadout_window (U:Matrix X S ℂ) (E:S→L) (a:S→ℂ) (e:L→ℝ) (T:ℝ) (x:X):
    (U*windowDensity (e∘E) a T*Uᴴ) x x =
      sandwichDiag (U*groupMatrix E a) (kernel e (fun g=>avg (phase g) T)) x := by
  rw [group_window_exact, sandwichDiag,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem groupReadout_hybrid (U:Matrix X S ℂ) (E:S→L) (a:S→ℂ) (e:L→ℝ)
    (P Q:L→Prop) [DecidablePred P] [DecidablePred Q] (x:X):
    (U*hybridDensity (e∘E) a (P∘E) (Q∘E)*Uᴴ) x x =
      sandwichDiag (U*groupMatrix E a) (hybridKernel e P Q) x := by
  rw [group_hybrid_exact,sandwichDiag,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

open FractalInformationBounds in
theorem actual_grouped_threshold (U:Matrix X S ℂ) (hU:Uᴴ*U=1)
    (E:S→L) (a:S→ℂ) (e:L→ℝ) (T u v c:ℝ)
    (hT:0<T) (hu:0≤u) (hv:0<v) (hc:0<c)
    (ha:∑ i,Complex.normSq (a i)=1)
    (hgap:∀ k l,e k≠e l→c*max |e k| |e l|≤|e k-e l|):
    (∑ x,‖(U*windowDensity (e∘E) a T*Uᴴ) x x-
      (U*hybridDensity (e∘E) a ((fun k=>T*|e k|≤u)∘E) ((fun k=>v≤T*|e k|)∘E)*Uᴴ) x x‖)≤
      2*Real.sqrt (∑ k,if T*|e k|≤u∨v≤T*|e k| then 0 else groupMass E a k)+
      (Fintype.card L:ℝ)*max (2*u) (2/(c*v)) := by
  simp_rw [groupReadout_window,groupReadout_hybrid]
  exact grouped_threshold_readout _ (groupMass E a) e T u v c hT hu hv hc
    (groupMass_nonneg E a) (groupReadout_gram U hU E a) ((groupMass_sum E a).trans ha) hgap

#print axioms groupReadout_gram
#print axioms groupReadout_window
#print axioms groupReadout_hybrid
#print axioms actual_grouped_threshold
end FractalTimeGrouping
