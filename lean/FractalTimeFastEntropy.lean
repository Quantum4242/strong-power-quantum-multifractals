import FractalTimeTypeEntropy

/-! Exact fast-sector Shannon entropy rate obtained from its empirical
weak limit and the uniform finite type-class entropy estimate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalEmpirical FractalTimeCLT FractalIIDMoments FractalEntropyFinite FractalHaar
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem fast_shannon_rate (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hE:∀ i,E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ) :
    Tendsto (fun n=>entropy (fastWord U x E c s n)/(n:ℝ)) atTop
      (𝓝 ((1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*∫ g,entropy (phaseProb U x E g) ∂μ E)) := by
  let Q:=fastWord U x E c s
  have hcont : Continuous (entropy (W:=V)) := by
    unfold entropy
    exact continuous_finsetSum _ (fun i _=>Real.continuous_negMulLog.comp (continuous_apply i))
  have hweak:=fast_empirical_weak_limit U hU x E hE hu hv c hc s entropy hcont
  have hlogdiv:Tendsto (fun n:ℕ=>Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsmall:Tendsto (fun n:ℕ=>((Fintype.card V:ℝ)*2+1)*(Real.log 2/(n:ℝ)+Real.log (n:ℝ)/(n:ℝ))+
      ((Fintype.card V:ℝ)+2)*(n:ℝ)⁻¹) atTop (𝓝 0) := by
    have hh := ((((hinv.const_mul (Real.log 2)).add hlogdiv).const_mul ((Fintype.card V:ℝ)*2+1))).add
      (hinv.const_mul ((Fintype.card V:ℝ)+2))
    simpa [div_eq_mul_inv] using hh
  have herr : Tendsto (fun n=>dist (empiricalTest Q entropy n) (entropy (Q n)/(n:ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n=>dist_nonneg) _ hsmall
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn':0<(n:ℝ):=by positivity
    have hN:1≤(n:ℝ):=by exact_mod_cast hn
    have hh:Real.log ((n:ℝ)+1)≤Real.log 2+Real.log (n:ℝ):=by
      rw [←Real.log_mul (by norm_num) hn'.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have hb:=exchangeable_entropy_error (Q n) (fastWord_nonneg U x E c s n)
      (fastWord_mass_le U hU x E hu c s n) (fastWord_perm U x E c s n) hn
    rw [Real.dist_eq,abs_sub_comm,←mul_div_cancel_right₀ (empiricalTest Q entropy n) hn'.ne',
      ←sub_div,abs_div,abs_of_pos hn']
    unfold empiricalTest
    rw [mul_comm (∑ w:Fin n→V,Q n w*entropy (fun v=>empirical v w)) (n:ℝ)]
    apply (div_le_div_of_nonneg_right hb hn'.le).trans
    unfold typeError
    have hdiv:=div_le_div_of_nonneg_right hh hn'.le
    have hfac:=mul_le_mul_of_nonneg_left hdiv (show 0≤(Fintype.card V:ℝ)*2+1 by positivity)
    push_cast
    rw [add_div] at hfac
    have he : (1+(Fintype.card V:ℝ)*Real.log ((n:ℝ)+1)+
      ((Fintype.card V:ℝ)+1)*(Real.log ((n:ℝ)+1)+1))/(n:ℝ)=
      ((Fintype.card V:ℝ)*2+1)*(Real.log ((n:ℝ)+1)/(n:ℝ))+
      ((Fintype.card V:ℝ)+2)*(n:ℝ)⁻¹ := by ring
    rw [he]
    linarith only [hfac]
  exact hweak.congr_dist herr

#print axioms fast_shannon_rate
end FractalTimeGrouping
