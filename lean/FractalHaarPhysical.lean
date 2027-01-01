import FractalHaar
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The actual finite-dimensional probability formula with a constructed,
common, Haar probability model at every depth. No supplied character
model, separation, probability measure, or orthogonality premise remains.
The base diagonalization is the only remaining spectral premise. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate
namespace FractalHaarPhysical
open FractalHaar FractalBridge FractalPhysical FractalCesaro FractalCollision FractalProduct
variable {V K:Type*} [Fintype V] [DecidableEq V] [Fintype K]

def finWord (a:K→V) : Fin (Fintype.card K)→V := a ∘ (Fintype.equivFin K).symm

theorem reindex_energy (lam:V→ℝ) (a:K→V) :
    eprod lam (finWord a)=energy lam a := by
  unfold eprod energy finWord
  exact (Fintype.equivFin K).symm.prod_comp (fun i=>lam (a i))

def pairPhase (lam:V→ℝ) (g:space lam) (a:K→V) : ℂ :=
    wordChar lam g (finWord a)

theorem pairPhase_mul (lam:V→ℝ) (u v:space lam) (a:K→V) :
    pairPhase lam (u*v) a=pairPhase lam u a*pairPhase lam v a := by
  unfold pairPhase
  rw [wordChar_mul,Circle.coe_mul]

theorem pairPhase_norm (lam:V→ℝ) (g:space lam) (a:K→V) :
    ‖pairPhase lam g a‖=1 := Circle.norm_coe _

theorem pairPhase_same (lam:V→ℝ) (a b:K→V)
    (h:energy lam a=energy lam b) (g:space lam) :
    pairPhase lam g a=pairPhase lam g b := by
  have he : eprod lam (finWord a)=eprod lam (finWord b) := by simp only [reindex_energy,h]
  exact congrArg (fun z:Circle => (z:ℂ)) (wordChar_equal _ _ _ he _)

theorem pairPhase_sep (lam:V→ℝ) (a b:K→V)
    (h:energy lam a≠energy lam b) :
    ∃ g:space lam, pairPhase lam g a≠pairPhase lam g b := by
  have he : eprod lam (finWord a)≠eprod lam (finWord b) := by simpa only [reindex_energy] using h
  obtain ⟨g,hg⟩ := wordChar_separate lam (finWord a) (finWord b) he
  exact ⟨g,fun hh=>hg (Circle.coe_injective hh)⟩

theorem pairPhase_integrable (lam:V→ℝ) (a b:K→V) :
    Integrable (fun g:space lam=>pairPhase lam g a*conj (pairPhase lam g b)) (μ lam) := by
  have h (w:K→V) : Continuous (fun g:space lam=>pairPhase lam g w) :=
    continuous_subtype_val.comp (continuous_wordChar lam (finWord w))
  apply Continuous.integrable_of_hasCompactSupport
  · exact (h a).mul ((h b).star)
  · exact HasCompactSupport.of_compactSpace _

def localReadout (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (g:space lam) (x y:V) : ℂ :=
  ∑ a, if lam a≠0 then baseCoeff U x y a * (g.2.1 a:ℂ) else 0

theorem wordChar_coe_prod (lam:V→ℝ) (g:space lam) (a:K→V)
    (ha:energy lam a≠0) :
    pairPhase lam g a=∏ i,(g.2.1 (a i):ℂ) := by
  unfold pairPhase wordChar
  have ha' : eprod lam (finWord a)≠0 := by simpa only [reindex_energy] using ha
  simp only [if_neg ha']
  unfold zprod
  calc
    _ = ∏ i,(g.2.1 (finWord a i):ℂ) := map_prod Circle.coeHom _ _
    _ = _ := (Fintype.equivFin K).symm.prod_comp (fun i=>(g.2.1 (a i):ℂ))

theorem productReadout (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ)
    (x y:K→V) (g:space lam) :
    charAmp (energy lam) (ampCoeff U x y) (pairPhase lam) g =
      ∏ i,localReadout lam U g (x i) (y i) := by
  unfold charAmp localReadout
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz:energy lam a=0
  · rw [if_neg (not_not_intro hz)]
    obtain ⟨i,hi,hi0⟩ := Finset.prod_eq_zero_iff.mp hz
    exact (Finset.prod_eq_zero hi (by simp [hi0])).symm
  · rw [if_pos hz,wordChar_coe_prod lam g a hz]
    unfold ampCoeff
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hzero : lam (a i)≠0 := fun hh=>hz (Finset.prod_eq_zero (mem_univ i) hh)
    rw [if_pos hzero]
    rfl

theorem physical_collision (lam:V→ℝ)
    (U:(Matrix V V ℂ)ˣ) (x y:K→V) :
    dephased lam U x y = collision (energy lam) (ampCoeff U x y) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem actual_haar_cesaro (B:Matrix V V ℂ) (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ)
    (hB:B=(U:Matrix V V ℂ)*Matrix.diagonal (fun a => (lam a:ℂ))*(↑U⁻¹:Matrix V V ℂ))
    (x y:K→V) :
    Tendsto (fun T:ℝ => avg (fun t => (Complex.normSq
      (CyclePilotMatrix.evolution (strongAdj B) t x y):ℂ)) T) atTop
      (𝓝 ((Complex.normSq ((if x=y then 1 else 0) -
        ∏ i,qEntry lam U (x i) (y i)):ℂ) +
        ∫ g,(Complex.normSq (∏ i,localReadout lam U g (x i) (y i)):ℂ) ∂μ lam)) := by
  have ht := actual_strong_cesaro B U lam hB x y
  have hc := physical_collision lam U x y
  have hz := actual_zeroAmp lam U x y
  have hp (g:space lam) := productReadout lam U x y g
  have hform := collision_character_formula (μ lam) (energy lam) (ampCoeff U x y)
    (pairPhase lam) (pairPhase_mul lam) (pairPhase_norm lam)
    (pairPhase_same lam) (pairPhase_sep lam) (pairPhase_integrable lam)
  have he : dephased lam U x y = (Complex.normSq ((if x=y then 1 else 0) -
      ∏ i,qEntry lam U (x i) (y i)):ℂ) +
      ∫ g,(Complex.normSq (∏ i,localReadout lam U g (x i) (y i)):ℂ) ∂μ lam := by
    exact hc.trans (by simpa only [hz,hp] using hform)
  exact he ▸ ht


#print axioms pairPhase_mul
#print axioms pairPhase_norm
#print axioms pairPhase_same
#print axioms pairPhase_sep
#print axioms pairPhase_integrable
#print axioms wordChar_coe_prod
#print axioms productReadout
#print axioms actual_haar_cesaro
end FractalHaarPhysical
