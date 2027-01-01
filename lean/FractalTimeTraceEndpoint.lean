import FractalTimeSpatialEndpoint
import FractalArithmeticTraceProfile
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Classical Finset MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate ComplexOrder Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalProduct FractalDensitySpectrum FractalWindowKernel FractalArithmetic FractalFiniteInfoEntropy
variable {S:Type*} [Fintype S] [DecidableEq S]

theorem hermitian_readout (U A:Matrix S S ℂ) (hA:A.IsHermitian):
    (U*A*Uᴴ).IsHermitian := by
  unfold Matrix.IsHermitian at hA ⊢
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hA,Matrix.mul_assoc]

theorem hermitian_diag_real (A:Matrix S S ℂ) (hA:A.IsHermitian) (x:S):
    A x x=((A x x).re:ℂ) := by
  have hh:=congrArg (fun B:Matrix S S ℂ=>B x x) hA
  simp only [Matrix.conjTranspose_apply,Complex.star_def] at hh
  have he:=congrArg Complex.im hh
  simp only [Complex.conj_im] at he
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    linarith

theorem hermitian_readout_norm_abs (U A B:Matrix S S ℂ) (hA:A.IsHermitian) (hB:B.IsHermitian) (x:S):
    ‖(U*A*Uᴴ) x x-(U*B*Uᴴ) x x‖=abs (((U*A*Uᴴ) x x).re-((U*B*Uᴴ) x x).re) := by
  have he:=hermitian_diag_real _ (hermitian_readout U A hA) x
  have hf:=hermitian_diag_real _ (hermitian_readout U B hB) x
  nth_rw 1 [he,hf]
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

#print axioms hermitian_readout
#print axioms hermitian_diag_real
#print axioms hermitian_readout_norm_abs
end FractalTimeGrouping

namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalProduct FractalDensitySpectrum FractalWindowKernel FractalArithmetic FractalFiniteInfoEntropy
variable {d:ℕ}
def physicalWordTraceDistance (ν:Measure ℝ) (U:Matrix (Fin d) (Fin d) ℂ) (x:Fin d)
    (E:Fin d→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ):ℝ :=
  cesaroTraceDistance ν (fun w:Fin n→Fin d=>c n*(∏ i,E (w i)))
    (wordAmp (fun k=>conj (U x k))) (criticalClock (fun i=>Complex.normSq (conj (U x i))) E c s n)

theorem realAlg_ac_word_trace_profile (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ)
    (hU:Uᴴ*U=1) (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,U x i≠0→E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    Tendsto (physicalWordTraceDistance ν U x E c s) atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
  let b:Fin d→ℂ:=fun i=>conj (U x i)
  let W:(n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ:=fun n=>tensor (K:=Fin n) U
  let e: (n:ℕ)→(Fin n→Fin d)→ℝ:=fun n w=>c n*(∏ i,E (w i))
  let T:=criticalClock (fun i=>Complex.normSq (b i)) E c s
  have hb : ∑ i,Complex.normSq (b i)=1 := by simpa only [b,Complex.normSq_conj] using hu
  have hbE : ∀ i,b i≠0→E i≠0 := by intro i hi; exact hE i (fun hh=>hi (by simp [b,hh]))
  have hbv : 0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |E j|) := by
    simpa only [b,Complex.normSq_conj] using hv
  have hW : ∀ n,(W n)ᴴ*W n=1 := by
    intro n
    dsimp [W]
    have hh:=tensor_isometry (K:=Fin n) U hU
    have hf : @Pi.instFintype (Fin n) (fun _=>Fin d) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→Fin d)):=Subsingleton.elim _ _
    rw [hf] at hh
    exact hh
  have hpos:=realAlg_ac_spatial_tv hd U hU x E hAlg hE hu hv c hc s ν hac
  have hp:(fun i:Fin d=>Complex.normSq (b i))=(fun i:Fin d=>Complex.normSq (U x i)) := by
    funext i
    exact Complex.normSq_conj _
  have hTV:Tendsto (fun n=> (1/2)*∑ y,‖(W n*timedDensity ν (e n) (wordAmp b) (T n)*(W n)ᴴ) y y-
      (W n*dephaseDensity (e n) (wordAmp b)*(W n)ᴴ) y y‖)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
    apply hpos.congr
    intro n
    unfold W e T
    rw [hp]
    rw [div_eq_mul_inv,mul_comm,show (2:ℝ)⁻¹=1/2 by norm_num]
    congr 1
    apply sum_congr rfl
    intro y _
    rw [hermitian_readout_norm_abs _ _ _ (timedDensity_hermitian ν _ _ _) (real_dephase_psd _ _).isHermitian]
  exact realAlg_ac_cesaro_trace_profile hd E hAlg b hb hbE hbv c hc s ν hac W hW hTV

#print axioms realAlg_ac_word_trace_profile
end FractalTimeGrouping
