import FractalTimeInvisibleEndpoint
import FractalTimeGraphCesaro
import FractalTimeFullPrefix

/-! Physical vertex readout, Cesàro baseline and normalized Shannon
dimension at the critical clock. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Classical Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalTimeGrouping
open FractalTimeCLT FractalIIDMoments FractalEntropyFinite FractalHaar FractalEmpirical
open FractalFiniteInfoEntropy FractalProduct FractalArithmetic FractalDensitySpectrum FractalSpectral
variable {d:ℕ}

theorem visible_cesaro_shannon_rate (U:Matrix (Fin d) (Fin d) ℂ) (hU:Uᴴ*U=1)
    (x:Fin d) (E:Fin d→ℝ) (hE:∀ i,U x i≠0→E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1):
    Tendsto (fun n=>entropy (dephasedPosition U x E n)/(n:ℝ)) atTop
      (𝓝 (∫ g,entropy (phaseProb U x E g) ∂μ E)) := by
  let p:=phaseProb U x E
  let M:=∫ g,entropy (p g) ∂μ E
  have hb (n:ℕ): |entropy (dephasedPosition U x E n)-(n:ℝ)*M|≤(d:ℝ)*Real.log ((n:ℝ)+1) := by
    have h := FractalShannon.mixture_entropy_error (μ E) p (phaseProb_nonneg U x E)
      (fun g=>phaseProb_sum U hU x E g hu) (phaseProb_cont U x E) n
    have he:dephasedPosition U x E n=FractalMixture.mixture (μ E) p :=
      funext (actual_time_prior_visible U x E hE n)
    rw [he]
    simpa [M] using h
  have hlog:Tendsto (fun n:ℕ=>Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs:Tendsto (fun n:ℕ=>(d:ℝ)*(Real.log 2/(n:ℝ)+Real.log (n:ℝ)/(n:ℝ))) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using ((hinv.const_mul (Real.log 2)).add hlog).const_mul (d:ℝ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hs ε hε,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn0
  have hnp:0<(n:ℝ):=by positivity
  have hh:Real.log ((n:ℝ)+1)≤Real.log 2+Real.log (n:ℝ):=by
    rw [←Real.log_mul (by norm_num) hnp.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  change dist (entropy (dephasedPosition U x E n)/(n:ℝ)) M<ε
  rw [Real.dist_eq,←mul_div_cancel_left₀ M hnp.ne',←sub_div,abs_div,abs_of_pos hnp]
  have h := (div_le_div_of_nonneg_right (hb n) hnp.le).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)) hnp.le)
  rw [Real.dist_eq,sub_zero,abs_lt] at hn
  exact h.trans_lt (by linarith [hn.2,show (d:ℝ)*(Real.log 2+Real.log n)/(n:ℝ)=(d:ℝ)*(Real.log 2/(n:ℝ)+Real.log n/(n:ℝ)) by ring])

def actualGraphLaw (B:Matrix (Fin d) (Fin d) ℂ) (hB:B.IsHermitian) (x:Fin d)
    (c:ℕ→ℝ) (s:ℝ) (ν:Measure ℝ) (n:ℕ) (y:Fin n→Fin d):ℝ :=
    ∫ t,Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B)
      (c n*criticalClock (physicalWeights B hB x) hB.eigenvalues c s n*t) y (fun _=>x)) ∂ν

theorem actualGraphLaw_eq (B:Matrix (Fin d) (Fin d) ℂ) (hB:B.IsHermitian) (x:Fin d)
    (c:ℕ→ℝ) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    actualGraphLaw B hB x c s ν=
      actualACWord (specBasis B hB:Matrix (Fin d) (Fin d) ℂ) x hB.eigenvalues c s ν :=
    funext fun n=>funext (graph_clock_actual_word B hB x c s ν hac n)

theorem rational_graph_AC_return (hd:0<d) (A:Matrix (Fin d) (Fin d) ℚ) (B:Matrix (Fin d) (Fin d) ℂ)
    (hB:B.IsHermitian) (hmap:B=A.map (algebraMap ℚ ℂ)) (x:Fin d)
    (hE:∀ i,physicalWeights B hB x i≠0→hB.eigenvalues i≠0)
    (hv:0<variance (physicalWeights B hB x) (fun j=>Real.log |hB.eigenvalues j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    Tendsto (fun n=>actualGraphLaw B hB x c s ν n (fun _=>x)) atTop
      (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal)^2)) := by
  rw [actualGraphLaw_eq B hB x c s ν hac]
  exact realAlg_ac_word_return hd _ (specBasis_isometry B hB) x _
    (rational_matrix_eigenvalues_integral A B hB hmap)
    (fun i hi=>hE i (fun hz=>hi (Complex.normSq_eq_zero.mp hz))) (physicalWeights_sum B hB x)
    hv c hc s ν hac

theorem rational_graph_AC_tv (hd:0<d) (A:Matrix (Fin d) (Fin d) ℚ) (B:Matrix (Fin d) (Fin d) ℂ)
    (hB:B.IsHermitian) (hmap:B=A.map (algebraMap ℚ ℂ)) (x:Fin d)
    (hE:∀ i,physicalWeights B hB x i≠0→hB.eigenvalues i≠0)
    (hv:0<variance (physicalWeights B hB x) (fun j=>Real.log |hB.eigenvalues j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    Tendsto (fun n=>(∑ y:Fin n→Fin d, |actualGraphLaw B hB x c s ν n y-
      dephasedPosition (specBasis B hB:Matrix (Fin d) (Fin d) ℂ) x hB.eigenvalues n y|)/2) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
  rw [actualGraphLaw_eq B hB x c s ν hac]
  have h:=realAlg_ac_spatial_tv hd _ (specBasis_isometry B hB) x _
    (rational_matrix_eigenvalues_integral A B hB hmap)
    (fun i hi=>hE i (fun hz=>hi (Complex.normSq_eq_zero.mp hz))) (physicalWeights_sum B hB x)
    hv c hc s ν hac
  apply h.congr
  intro n
  unfold actualACWord
  congr 1
  apply sum_congr rfl
  intro y _
  rw [dephasedDensity_scale_word _ _ _ c hc]
  have he:=congrArg Complex.re (dephasedPosition_entry (specBasis B hB:Matrix (Fin d) (Fin d) ℂ) x hB.eigenvalues n y)
  rw [Complex.ofReal_re] at he
  rw [←he]

#print axioms visible_cesaro_shannon_rate
#print axioms actualGraphLaw_eq
#print axioms rational_graph_AC_return
#print axioms rational_graph_AC_tv
end FractalTimeGrouping
