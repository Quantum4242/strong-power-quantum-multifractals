import FractalTimeSlowEmpirical

/-! Full empirical limiting law is the Gaussian-weighted initial
frequency atom and common Cesàro phase-prior mixture. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalHaar
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem hybrid_empirical_weak_limit (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|)) (hE:∀ i,E i≠0)
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ) (F:(V→ℝ)→ℝ) (hF:Continuous F):
    Tendsto (empiricalTest (hybridPosition U x E c s) F) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal*F (initialFrequency x)+
        (1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*∫ g,F (phaseProb U x E g) ∂μ E)) := by
  have hs:=slow_empirical_continuous_test U hU x E hu hv hE c hc s F hF
  have hf:=fast_empirical_weak_limit U hU x E hE hu hv c hc s F hF
  have h:=hs.add hf
  apply h.congr
  intro n
  unfold empiricalTest
  simp_rw [hybrid_word_eq,add_mul,sum_add_distrib]

theorem empirical_l1_transfer (P Q:(n:ℕ)→(Fin n→V)→ℝ) (x:V) (F:(V→ℝ)→ℝ)
    (hF:Continuous F) (hL1:Tendsto (fun n=>∑ w:Fin n→V,|P n w-Q n w|) atTop (𝓝 0)):
    Tendsto (fun n=>dist (empiricalTest P F n) (empiricalTest Q F n)) atTop (𝓝 0) := by
  have hcompact:IsCompact (box (V:=V)):=isCompact_Icc
  obtain ⟨u,hu,hmax⟩:=hcompact.exists_isMaxOn ⟨initialFrequency x,initialFrequency_box x⟩ (hF.abs.continuousOn)
  have hb (p:V→ℝ)(hp:p∈box):|F p|≤|F u|:=hmax hp
  have h:=hL1.mul_const |F u|
  simp only [zero_mul] at h
  apply squeeze_zero' (Eventually.of_forall fun n=>dist_nonneg) _ h
  filter_upwards [] with n
  rw [Real.dist_eq]
  unfold empiricalTest
  rw [←sum_sub_distrib]
  simp_rw [←sub_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul]
  rw [sum_mul]
  exact sum_le_sum fun w _=>mul_le_mul_of_nonneg_left (hb _ (empirical_box w)) (abs_nonneg _)

theorem actual_empirical_weak_limit_of_l1 (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|)) (hE:∀ i,E i≠0)
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ) (F:(V→ℝ)→ℝ) (hF:Continuous F)
    (P:(n:ℕ)→(Fin n→V)→ℝ)
    (hL1:Tendsto (fun n=>∑ y:Fin n→V,|P n y-hybridPosition U x E c s n y|) atTop (𝓝 0)):
    Tendsto (empiricalTest P F) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal*F (initialFrequency x)+
        (1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*∫ g,F (phaseProb U x E g) ∂μ E)) := by
  have hh:=hybrid_empirical_weak_limit U hU x E hu hv hE c hc s F hF
  have h:=empirical_l1_transfer P (hybridPosition U x E c s) x F hF hL1
  have he : Tendsto (fun n=>dist (empiricalTest (hybridPosition U x E c s) F n)
      (empiricalTest P F n)) atTop (𝓝 0) := by simpa only [dist_comm] using h
  exact hh.congr_dist he

#print axioms hybrid_empirical_weak_limit
#print axioms actual_empirical_weak_limit_of_l1
end FractalTimeGrouping
