import FractalArithmeticPowers
import FractalTimePhysical
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate Matrix
namespace FractalArithmetic
open FractalTimeGrouping FractalTypes FractalCesaro FractalPurity FractalDensitySpectrum FractalWindowKernel

/-- Canonical exact energy labels.  No artificial extra spectral labels are needed. -/
def productLabel {V:Type*} [Fintype V] (e:V→ℝ) (n:ℕ) (c:ℝ) :=
  {x // x∈univ.image (fun w:Fin n→V=>c*(∏ i,e (w i)))}

instance {V:Type*} [Fintype V] (e:V→ℝ) (n:ℕ) (c:ℝ) :
    Fintype (productLabel e n c) := by
  unfold productLabel
  infer_instance

def labelOf {V:Type*} [Fintype V] (e:V→ℝ) (n:ℕ) (c:ℝ) (w:Fin n→V) :
    productLabel e n c := ⟨c*(∏ i,e (w i)),mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩

theorem productLabel_gap {V:Type*} [Fintype V] (q:ℝ) (hq:1<q) (e:V→ℝ)
    (he:∀ i,∃ s a,e i=signedPow q s a) (n:ℕ) (c:ℝ) (hc:0<c)
    (k l:productLabel e n c) (hne:k.val≠l.val) :
    (1-q⁻¹)*max |k.val| |l.val|≤|k.val-l.val| := by
  obtain ⟨w,hw,hew⟩:=mem_image.mp k.property
  obtain ⟨z,hz,hez⟩:=mem_image.mp l.property
  rw [←hew,←hez] at hne ⊢
  exact geometric_product_gap q hq e he c hc w z hne

theorem productLabel_card {V:Type*} [Fintype V] [DecidableEq V] (e:V→ℝ)
    (n:ℕ) (c:ℝ) :
    Fintype.card (productLabel e n c) ≤ (n+1)^Fintype.card V := by
  unfold productLabel
  rw [Fintype.card_coe]
  have he : univ.image (fun w:Fin n→V=>c*(∏ i,e (w i))) =
      (univ.image (fun w:Fin n→V=>∏ i,e (w i))).image (c*·) := by
    rw [Finset.image_image]; rfl
  rw [he]
  exact Finset.card_image_le.trans (distinct_product_energies_le e n)

/-- Physical readout window bound with a fully discharged uniform gap
hypothesis for the signed-geometric spectral class. -/
theorem geometric_window_threshold {V X:Type*} [Fintype V] [DecidableEq V] [Fintype X]
    (q:ℝ) (hq:1<q) (e:V→ℝ) (he:∀ i,∃ s a,e i=signedPow q s a)
    (n:ℕ) (c:ℝ) (hc:0<c)
    (U:Matrix X (Fin n→V) ℂ) (hU:Uᴴ*U=1) (a:(Fin n→V)→ℂ)
    (ha:∑ i,Complex.normSq (a i)=1)
    (T u v:ℝ) (hT:0<T) (hu:0≤u) (hv:0<v) :
    (∑ x,‖(U*windowDensity (fun w=>c*(∏ i,e (w i))) a T*Uᴴ) x x-
      (U*hybridDensity (fun w=>c*(∏ i,e (w i))) a
         (fun w=>T*|c*(∏ i,e (w i))|≤u) (fun w=>v≤T*|c*(∏ i,e (w i))|)*Uᴴ) x x‖)≤
      2*Real.sqrt (∑ k:productLabel e n c,if T*|k.val|≤u∨v≤T*|k.val| then 0
        else groupMass (labelOf e n c) a k)+
      ((n+1:ℕ)^Fintype.card V:ℝ)*max (2*u) (2/((1-q⁻¹)*v)) := by
  have h := actual_grouped_threshold U hU (labelOf e n c) a Subtype.val T u v (1-q⁻¹) hT hu hv
    (geometric_gap_positive q hq) ha (productLabel_gap q hq e he n c hc)
  refine h.trans ?_
  gcongr
  · exact_mod_cast productLabel_card e n c

#print axioms productLabel_gap
#print axioms productLabel_card
#print axioms geometric_window_threshold
end FractalArithmetic
