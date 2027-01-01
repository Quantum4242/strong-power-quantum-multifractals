import FractalArithmeticWeightedLimit
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate Matrix
namespace FractalTimeGrouping
open FractalDensitySpectrum FractalCesaro FractalWindowKernel
variable {S X L:Type*} [Fintype S] [DecidableEq S] [Fintype X] [Fintype L] [DecidableEq L]

def weightedDensity (E:S→ℝ) (a:S→ℂ) (T:ℝ) (g:ℝ→ℝ):Matrix S S ℂ :=
  fun i j=>a i*conj (a j)*weightedKernel g (T*(E i-E j))

def weightedHybridDensity (E:S→ℝ) (a:S→ℂ) (P Q:S→Prop)
    [DecidablePred P] [DecidablePred Q] (g:ℝ→ℝ):Matrix S S ℂ :=
  weightedKernel g 0 • hybridDensity E a P Q

theorem weighted_density_readout (U:Matrix X S ℂ) (E:S→L) (a:S→ℂ) (e:L→ℝ)
    (T:ℝ) (g:ℝ→ℝ) (x:X):
    (U*weightedDensity (e∘E) a T g*Uᴴ) x x =
      sandwichDiag (U*groupMatrix E a) (kernel e (fun z=>weightedKernel g (T*z))) x := by
  have h : weightedDensity (e∘E) a T g =
      groupMatrix E a*kernel e (fun z=>weightedKernel g (T*z))*(groupMatrix E a)ᴴ := by
    rw [groupMatrix_kernel]
    rfl
  rw [h,sandwichDiag,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem weighted_hybrid_readout (U:Matrix X S ℂ) (E:S→L) (a:S→ℂ) (e:L→ℝ)
    (P Q:L→Prop) [DecidablePred P] [DecidablePred Q] (g:ℝ→ℝ) (x:X):
    (U*weightedHybridDensity (e∘E) a (P∘E) (Q∘E) g*Uᴴ) x x =
      sandwichDiag (U*groupMatrix E a) (weightedHybridKernel e P Q g) x := by
  have hK : weightedHybridKernel e P Q g=weightedKernel g 0 • hybridKernel e P Q := by
    ext k l
    by_cases h:(P k∧P l)∨(Q k∧Q l∧e k=e l) <;> simp [weightedHybridKernel,hybridKernel,h]
  rw [weightedHybridDensity,group_hybrid_exact,hK,sandwichDiag,Matrix.conjTranspose_mul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

#print axioms weighted_density_readout
#print axioms weighted_hybrid_readout
end FractalTimeGrouping

namespace FractalArithmetic
open FractalTimeGrouping FractalDensitySpectrum FractalCesaro FractalWindowKernel FractalTimeCLT FractalIIDMoments
variable {d:ℕ}
set_option backward.isDefEq.respectTransparency false

theorem realAlg_weighted_physical_limit (hd:0<d) (e:Fin d→ℝ) (he:∀ i,IsIntegral ℚ (e i)) (hE:∀ i,e i≠0)
    (b:Fin d→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hvar:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |e j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (U:(n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ) (hU:∀ n,(U n)ᴴ*U n=1)
    (f:ℝ→ℝ) (hf:Integrable f):
    let p := fun i=>Complex.normSq (b i)
    let T := criticalClock p e c s
    let r := fun n:ℕ=>Real.sqrt (Real.sqrt (n:ℝ))
    Tendsto (fun n=>∑ x,‖(U n*weightedDensity (fun w:Fin n→Fin d=>c n*(∏ i,e (w i))) (wordAmp b) (T n) f*(U n)ᴴ) x x-
      (U n*weightedHybridDensity (fun w:Fin n→Fin d=>c n*(∏ i,e (w i))) (wordAmp b)
        (fun w=>T n*|c n*(∏ i,e (w i))|≤Real.exp (-r n))
        (fun w=>Real.exp (r n)≤T n*|c n*(∏ i,e (w i))|) f*(U n)ᴴ) x x‖) atTop (𝓝 0) := by
  letI := spectrumField_numberField e he
  have h := algebraic_weighted_limit hd (spectrumEmbedding e) (fieldLetter e) (fieldLetter_nonzero e hE) b hb hvar c hc s U hU f hf
  change Tendsto (weightedCriticalError e b c s U f) atTop (𝓝 0) at h
  apply h.congr'
  filter_upwards [] with n
  unfold weightedCriticalError
  simp_rw [←weighted_density_readout,←weighted_hybrid_readout]
  rfl

#print axioms realAlg_weighted_physical_limit
end FractalArithmetic
