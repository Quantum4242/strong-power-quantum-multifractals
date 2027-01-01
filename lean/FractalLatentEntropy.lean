import FractalLatentLogIntegral

noncomputable section
open Classical Finset MeasureTheory Filter Set FractalEntropyFinite
open scoped Topology BigOperators
set_option maxHeartbeats 600000
namespace FractalLatent

lemma circleA_param_cont (z:Circle) : Continuous (fun r:ℝ=>circleA r z) := by unfold circleA; fun_prop

theorem circleA_log_endpoint :
    (∫ z:Circle,circleA 1 z * Real.log (circleA 1 z) ∂circleLaw)=2 := by
  let l:=𝓝[Set.Iio 1] (1:ℝ)
  let F:=fun (r:ℝ) (z:Circle)=>circleA r z*Real.log (circleA r z)
  have hcont (r:ℝ):Continuous (F r) := Real.continuous_mul_log.comp (circleA_cont r)
  have hlim (z:Circle):Tendsto (fun r=>F r z) l (𝓝 (F 1 z)) :=
    (Real.continuous_mul_log.comp (circleA_param_cont z)).continuousAt.continuousWithinAt
  have hev:∀ᶠ r in l,0≤r ∧ r<1 := by
    unfold l
    filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (s:=Set.Iio (1:ℝ))) (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with r hr hr'
    exact ⟨hr'.le,hr⟩
  have hbound:∃ C,∀ᶠ r in l,∀ᵐ z ∂circleLaw, ‖F r z‖≤C := by
    obtain ⟨a,ha,hmax⟩:=isCompact_Icc.exists_isMaxOn
      (show (Icc (0:ℝ) 4).Nonempty from ⟨0,by norm_num⟩)
      Real.continuous_mul_log.norm.continuousOn
    refine ⟨‖a*Real.log a‖,?_⟩
    filter_upwards [hev] with r hr
    exact Eventually.of_forall (fun z=>hmax ⟨circleA_nonneg r z,circleA_le_four r hr.1 hr.2.le z⟩)
  have ht:=tendsto_integral_filter_of_norm_le_const
    (μ:=circleLaw) (l:=l) (F:=F)
    (Eventually.of_forall fun r=>(hcont r).aestronglyMeasurable)
    hbound (Eventually.of_forall hlim)
  have hval:∀ᶠ r in l,(∫ z,F r z ∂circleLaw)=2*r^2 :=
    hev.mono fun r hr=>circleA_log_interior r hr.1 hr.2
  have hu:Tendsto (fun r:ℝ=>2*r^2) l (𝓝 2) := by
    have h:(Continuous fun r:ℝ=>2*r^2):=by fun_prop
    have hh:ContinuousWithinAt (fun r:ℝ=>2*r^2) (Set.Iio 1) 1 :=
      (h.continuousAt (x:=1)).continuousWithinAt
    unfold ContinuousWithinAt at hh
    simpa only [one_pow,mul_one,l] using hh
  have hl:NeBot l:=by unfold l; infer_instance
  have he: (fun r:ℝ=>2*r^2)=ᶠ[l](fun r=>∫ z,F r z ∂circleLaw) := hval.mono fun r h=>h.symm
  exact tendsto_nhds_unique ht (hu.congr' he)

lemma circleA_log_eq (r:ℝ) (hr:0≤r) (hr1:r≤1):
    (∫ z:Circle,circleA r z * Real.log (circleA r z) ∂circleLaw)=2*r^2 := by
  rcases eq_or_lt_of_le hr1 with h|h
  · rw [h]; simpa using circleA_log_endpoint
  · exact circleA_log_interior r hr h

lemma negMulLog_circleA_scale (c r:ℝ) (hc:0<c) (hr:0≤r) (hr1:r≤1):
    (∫ z:Circle,Real.negMulLog (c*circleA r z) ∂circleLaw)=
      -(c*(1+r^2)*Real.log c+2*c*r^2) := by
  simp_rw [Real.negMulLog_mul]
  have hi:Integrable (circleA r) circleLaw:=
    (circleA_cont r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj:Integrable (fun z:Circle=>Real.negMulLog (circleA r z)) circleLaw:=
    (Real.continuous_negMulLog.comp (circleA_cont r)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁: Integrable (fun z:Circle=>circleA r z*Real.negMulLog c) circleLaw:=hi.mul_const _
  have h₂: Integrable (fun z:Circle=>c*Real.negMulLog (circleA r z)) circleLaw:=hj.const_mul _
  rw [integral_add h₁ h₂,integral_mul_const,integral_const_mul,ave_circleA]
  have h: (∫ z:Circle,Real.negMulLog (circleA r z) ∂circleLaw)= -(2*r^2) := by
    simp_rw [Real.negMulLog_def,neg_mul]
    rw [integral_neg,circleA_log_eq r hr hr1]
  rw [h,Real.negMulLog_def]
  ring

lemma latent_special (d y:Fin 4) (z:Circle):
    latent d z y=if y=d then (9/16:ℝ)*circleA (1/3) (-z) else (1/16:ℝ)*circleA 1 z := by
  unfold latent
  simp_rw [circleA_formula]
  simp only [Circle.coe_neg,Complex.neg_re]
  split_ifs <;> ring

lemma latent_entropy_coord_avg (d y:Fin 4):
    (∫ z:Circle,Real.negMulLog (latent d z y) ∂circleLaw)=
      if y=d then -(5/8*Real.log (9/16)+(1/8:ℝ)) else -(1/8*Real.log (1/16)+(1/8:ℝ)) := by
  by_cases hy:y=d
  · simp_rw [latent_special,if_pos hy]
    have h:=integral_mul_left_eq_self (μ:=circleLaw) (fun z:Circle=>Real.negMulLog ((9/16:ℝ)*circleA (1/3) z)) (-1:Circle)
    simp only [neg_one_mul] at h
    rw [h,negMulLog_circleA_scale (9/16) (1/3) (by norm_num) (by norm_num) (by norm_num)]
    ring
  · simp_rw [latent_special,if_neg hy]
    rw [negMulLog_circleA_scale (1/16) 1 (by norm_num) (by norm_num) (by norm_num)]
    ring

theorem exact_c4_entropy (d:Fin 4):
    (∫ z:Circle,entropy (latent d z) ∂circleLaw)=4*Real.log 2-5/4*Real.log 3-1/2 := by
  unfold entropy
  have hI (y:Fin 4): Integrable (fun z:Circle=>Real.negMulLog (latent d z y)) circleLaw :=
    (Real.continuous_negMulLog.comp (latent_continuous d y)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun y _=>hI y)]
  simp_rw [latent_entropy_coord_avg]
  have h:(∑ y:Fin 4,if y=d then -(5/8*Real.log (9/16)+(1/8:ℝ)) else -(1/8*Real.log (1/16)+(1/8:ℝ)))=
      -(5/8*Real.log (9/16)+(1/8:ℝ))+3*(-(1/8*Real.log (1/16)+(1/8:ℝ))) := by
    fin_cases d <;> simp [Fin.sum_univ_succ] <;> ring
  rw [h,Real.log_div (by norm_num : (9:ℝ)≠0) (by norm_num : (16:ℝ)≠0),
    Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (16:ℝ)≠0),Real.log_one,
    show (9:ℝ)=3^2 by norm_num,show (16:ℝ)=2^4 by norm_num,Real.log_pow,Real.log_pow]
  ring

#print axioms circleA_log_endpoint
#print axioms exact_c4_entropy
end FractalLatent
