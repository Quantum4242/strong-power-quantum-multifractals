import FractalTimeHybridEntropyRate
import FractalFiniteInfoEntropyTimingDensity
import FractalFiniteInfoWordProfile

/-! Actual absolutely continuous observation laws: the grouped L1 error
transfers the hybrid Shannon rate to the physical position readout. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalIIDMoments FractalEntropyFinite FractalHaar FractalEmpirical
open FractalFiniteInfoEntropy FractalProduct FractalDensitySpectrum FractalFiniteInfo
variable {d:ℕ}

def actualACWord (U:Matrix (Fin d) (Fin d) ℂ) (x:Fin d) (E:Fin d→ℝ)
    (c:ℕ→ℝ) (s:ℝ) (ν:Measure ℝ) (n:ℕ) (y:Fin n→Fin d):ℝ :=
  ((tensor (K:=Fin n) U *
      timedDensity ν (fun w:Fin n→Fin d=>c n*(∏ k,E (w k))) (wordAmp (fun k=>conj (U x k)))
      (criticalClock (fun k=>Complex.normSq (U x k)) E c s n)
      *(tensor (K:=Fin n) U)ᴴ) y y).re

lemma actualACWord_nonneg (U:Matrix (Fin d) (Fin d) ℂ) (x:Fin d) (E:Fin d→ℝ)
    (c:ℕ→ℝ) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (n:ℕ) (y:Fin n→Fin d):
    0≤actualACWord U x E c s ν n y := by
  let W := tensor (K:=Fin n) U
  let A := timedDensity ν (fun w:Fin n→Fin d=>c n*(∏ k,E (w k))) (wordAmp (fun k=>conj (U x k)))
      (criticalClock (fun k=>Complex.normSq (U x k)) E c s n)
  have hA : A.PosSemidef := timedDensity_psd _ _ _ _
  have hW : (W*A*Wᴴ).PosSemidef := hA.mul_mul_conjTranspose_same W
  have h:=hW.diag_nonneg (i:=y)
  exact (Complex.nonneg_iff.mp h).1

lemma actualACWord_sum (U:Matrix (Fin d) (Fin d) ℂ) (hU:Uᴴ*U=1) (x:Fin d) (E:Fin d→ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1) (c:ℕ→ℝ) (s:ℝ) (ν:Measure ℝ)
    [IsProbabilityMeasure ν] (n:ℕ):
    ∑ y:Fin n→Fin d,actualACWord U x E c s ν n y=1 := by
  let W := tensor (K:=Fin n) U
  let A := timedDensity ν (fun w:Fin n→Fin d=>c n*(∏ k,E (w k))) (wordAmp (fun k=>conj (U x k)))
      (criticalClock (fun k=>Complex.normSq (U x k)) E c s n)
  have hW : Wᴴ*W=1 := by
    dsimp [W]
    have hh := tensor_isometry (K:=Fin n) U hU
    have hi : @Pi.instFintype (Fin n) (fun _=>Fin d) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→Fin d)):=Subsingleton.elim _ _
    rw [hi] at hh
    exact hh
  have ha := wordAmp_sum (fun k=>conj (U x k)) (by simpa [Complex.normSq_conj] using hu) n
  have hA:A.trace=1:=timedDensity_trace _ _ _ _ ha
  have htrace : (W*A*Wᴴ).trace=1:=by
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hW,Matrix.one_mul,hA]
  have hreal:=congrArg Complex.re htrace
  simpa [actualACWord,W,A,Matrix.trace,Matrix.diag,Complex.re_sum] using hreal

theorem actual_AC_shannon_rate_of_l1 (U:Matrix (Fin d) (Fin d) ℂ) (hU:Uᴴ*U=1)
    (x:Fin d) (E:Fin d→ℝ) (hE:∀ i,E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (hl1:Tendsto (fun n=>∑ y:Fin n→Fin d,|actualACWord U x E c s ν n y-hybridPosition U x E c s n y|) atTop (𝓝 0)):
    Tendsto (fun n=>entropy (actualACWord U x E c s ν n)/(n:ℝ)) atTop
      (𝓝 ((1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*∫ g,entropy (phaseProb U x E g) ∂μ E)) := by
  letI : Nonempty (Fin d) := ⟨x⟩
  let P:=actualACWord U x E c s ν
  let Q:(n:ℕ)→(Fin n→Fin d)→ℝ:=fun n y=>if n=0 then 0 else hybridPosition U x E c s n y
  have hp : ∀ n y,0≤P n y:=actualACWord_nonneg U x E c s ν
  have hp1 (n:ℕ) (y:Fin n→Fin d):P n y≤1:=by
    rw [←actualACWord_sum U hU x E hu c s ν n]
    exact single_le_sum (fun w _=>hp n w) (mem_univ y)
  have hq(n:ℕ) (y:Fin n→Fin d):0≤Q n y:=by
    unfold Q
    split
    · exact le_rfl
    · rw [hybrid_word_eq]
      exact add_nonneg (Complex.normSq_nonneg _) (fastWord_nonneg U x E c s n y)
  have hq1 (n:ℕ) (y:Fin n→Fin d):Q n y≤1:=by
    by_cases hn:n=0
    · simp [Q,hn]
    · have hs:=hybrid_mass_le U hU x E c s hu n (Nat.pos_of_ne_zero hn)
      have he : Q n = fun y=>slowWord U x E c s n y+fastWord U x E c s n y:=by
        funext y
        simp [Q,hn,hybrid_word_eq]
      apply (single_le_sum (fun w _=>hq n w) (mem_univ y)).trans
      rw [he]
      exact hs
  have he:Tendsto (fun n=>∑ y,|P n y-Q n y|) atTop (𝓝 0) := by
    apply hl1.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [P,Q,hn.ne']
  have hh:=word_entropy_l1_transfer P Q hp hq hp1 hq1 he
  have hhy:=hybrid_shannon_rate U hU x E hE hu hv c hc s
  have hQ:Tendsto (fun n=>entropy (Q n)/(n:ℝ)) atTop
      (𝓝 ((1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*∫ g,entropy (phaseProb U x E g) ∂μ E)) := by
    apply hhy.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [Q,hn.ne']
  have hh':=hh.add hQ
  simp only [zero_add] at hh'
  apply hh'.congr
  intro n
  ring

#print axioms actualACWord_nonneg
#print axioms actualACWord_sum
#print axioms actual_AC_shannon_rate_of_l1
end FractalTimeGrouping
