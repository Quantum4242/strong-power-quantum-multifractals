import FractalLatentExponent

/-! The entropy range of the explicit latent curve is the entire unit
interval, and physical pointwise dimensions outside it are excluded.
This does not yet assert a Hausdorff measure theorem. -/
noncomputable section
open Classical Finset MeasureTheory Filter Set FractalEmpirical FractalEntropyFinite FractalSwitch
open scoped Topology BigOperators
namespace FractalLatent

lemma latent_le_one (d y:Fin 4) (z:Circle):latent d z y≤1 := by
  rw [←latent_sum d z]
  exact single_le_sum (fun j _=>latent_nonneg d z j) (mem_univ y)

lemma latent_entropy_range (d:Fin 4) (z:Circle):
    0≤entropy (latent d z) ∧ entropy (latent d z)≤Real.log 4 := by
  exact ⟨entropy_nonneg _ (latent_nonneg d z) (fun y=>latent_le_one d y z),
    by simpa using entropy_le_log_card _ (latent_nonneg d z) (latent_sum d z)⟩

lemma entropy_delta (d:Fin 4) : entropy (latent d 1)=0 := by
  unfold entropy
  simp_rw [latent_delta]
  apply sum_eq_zero
  intro v _
  split_ifs <;> simp

lemma entropy_uniform (d:Fin 4) : entropy (latent d (-1))=Real.log 4 := by
  unfold entropy
  simp_rw [latent_uniform,Real.negMulLog_def]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,Real.log_div (by norm_num) (by norm_num),Real.log_one]
  ring

theorem all_latent_dimensions (d:Fin 4) (a:ℝ) (ha:0≤a) (ha1:a≤1):
    ∃ z:Circle,entropy (latent d z)/Real.log 4=a := by
  let f:=fun t:ℝ=>entropy (latent d (Circle.exp t))/Real.log 4
  have hf:Continuous f:=by
    unfold f entropy
    apply Continuous.div_const
    exact continuous_finsetSum _ (fun v _=>Real.continuous_negMulLog.comp ((latent_continuous d v).comp Circle.exp.continuous))
  have hL:0<Real.log 4:=Real.log_pos (by norm_num)
  have h0:f 0=0:=by simp [f,entropy_delta]
  have hpi':Circle.exp Real.pi=(-1:Circle):=by
    apply Circle.ext
    simp [Circle.coe_exp,Complex.exp_pi_mul_I]
  have hpi:f Real.pi=1:=by simp [f,hpi',entropy_uniform,hL.ne']
  have h := intermediate_value_Icc Real.pi_pos.le hf.continuousOn
  have ha':a∈Icc (f 0) (f Real.pi):=by rw [h0,hpi]; exact ⟨ha,ha1⟩
  obtain ⟨t,ht,he⟩:=h ha'
  exact ⟨Circle.exp t,he⟩

lemma physical_le_one (n:ℕ) (d:Fin 4) (w:Fin n→Fin 4):
    P (fun _=>d) w≤1 := by
  have he:=P_sum (fun _:Fin n=>d)
  rw [←he]
  exact single_le_sum (fun j _=>P_nonneg' _ j) (by simp)

theorem localRate_nonneg (n:ℕ) (d:Fin 4) (w:Fin (n+1)→Fin 4) :
    0≤localRate n (P (fun _=>d) w) := by
  unfold localRate
  apply div_nonneg
  · exact neg_nonneg.mpr (Real.log_nonpos (P_positive _ _).le (physical_le_one _ _ _))
  · exact mul_nonneg (by positivity) (Real.log_pos (by norm_num)).le

theorem global_local_range (d:Fin 4) (w:(n:ℕ)→Fin (n+1)→Fin 4) (a:ℝ)
    (ha:Tendsto (fun n=>localRate n (P (fun _=>d) (w n))) atTop (𝓝 a)) :
    0≤a ∧ a≤1 := by
  constructor
  · exact ge_of_tendsto' ha (fun n=>localRate_nonneg n d (w n))
  · by_contra! h
    let L:=Real.log 4
    let δ:ℝ:=(a-1)/2
    have hδ:0<δ:=by dsimp [δ]; linarith
    have hL:0<L:=Real.log_pos (by norm_num)
    let r:=Real.exp (-δ*L)
    have hr:0<r:=Real.exp_pos _
    have hr1:r<1:=Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) hL)
    obtain ⟨C,hC,hlo⟩:=P_prior_lower d d (Or.inl rfl) (-1) r hr hr1
    have hconst:Tendsto (fun n:ℕ=>Real.log C/((n:ℝ)+1)) atTop (𝓝 0) := by
      have hh:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop :=by
        simpa [Function.comp_def,Nat.cast_add] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hh).const_mul (Real.log C)
    have hupper:Tendsto (fun n:ℕ=>1+δ-(Real.log C/((n:ℝ)+1))/L) atTop (𝓝 (1+δ)) := by
      simpa using ((hconst.div_const L).const_sub (1+δ))
    have hbound (n:ℕ):localRate n (P (fun _=>d) (w n))≤1+δ-(Real.log C/((n:ℝ)+1))/L := by
      have hh:=hlo (n+1) (w n)
      have he:prob (latent d (-1)) (w n)=(1/4:ℝ)^(n+1):=by simp [prob,latent_uniform]
      rw [he] at hh
      have hb:=Real.log_le_log (mul_pos hC (mul_pos (pow_pos hr _) (pow_pos (by norm_num) _))) hh
      rw [Real.log_mul hC.ne' (mul_ne_zero (pow_ne_zero _ hr.ne') (by positivity)),
        Real.log_mul (pow_ne_zero _ hr.ne') (by positivity),Real.log_pow,Real.log_pow,
        Real.log_div (by norm_num) (by norm_num),Real.log_one] at hb
      have hlog:Real.log r= -δ*L:=Real.log_exp _
      rw [hlog] at hb
      unfold localRate
      have hN:0<(n:ℝ)+1:=by positivity
      apply (div_le_iff₀ (mul_pos hN hL)).2
      change -Real.log (P (fun _=>d) (w n))≤(1+δ-(Real.log C/((n:ℝ)+1))/L)*(((n:ℝ)+1)*L)
      rw [show (1+δ-(Real.log C/((n:ℝ)+1))/L)*(((n:ℝ)+1)*L)=((n:ℝ)+1)*L*(1+δ)-Real.log C by field_simp [hL.ne',hN.ne'] <;> ring]
      push_cast at hb
      dsimp [L] at hb ⊢
      nlinarith
    have hh:=le_of_tendsto_of_tendsto' ha hupper hbound
    dsimp [δ] at hh
    linarith

#print axioms all_latent_dimensions
#print axioms global_local_range
end FractalLatent
