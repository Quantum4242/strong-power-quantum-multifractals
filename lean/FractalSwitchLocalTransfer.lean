import FractalSwitchSlotRatio

/-! Full pointwise comparison for the all-opposite matching and a
single exceptional coordinate; normalized logarithms differ by o(1).
No assumption on the input/output sequences is made. -/
noncomputable section
open Classical Finset Filter Polynomial
open scoped Topology
namespace FractalSwitch
variable {K:Type*} [Fintype K]

lemma coeffMass_nonneg (p:Polynomial ℝ) (n:ℕ):0≤coeffMass p n :=
  sum_nonneg fun _ _=>sq_nonneg _

lemma P_positive (x y:K→Fin 4) : 0<P x y := by
  rw [P_mass]
  have h0 : (polyOf (rowCoeff x y)).coeff 0≠0 := by
    rw [poly_linear,coeff_zero_bound]
    apply prod_ne_zero_iff.mpr
    intro i _
    rcases r_cases (x i) (y i) with h|h <;> norm_num [rowCoeff,h]
  have h1 : 0<coeffMass (polyOf (rowCoeff x y)) (Fintype.card K) := by
    unfold coeffMass
    exact (sq_pos_of_ne_zero h0).trans_le (single_le_sum (fun _ _=>sq_nonneg _) (mem_range.mpr (Nat.zero_lt_succ _)))
  exact div_pos (add_pos_of_pos_of_nonneg h1 (coeffMass_nonneg _ _)) (by norm_num)

lemma move_residual (n:ℕ) (d:Fin n→Bool) (i:Fin n)
    (hd:∀ j, j≠i → d j=false) (y:Word n) (j:Fin n) (hj:j≠i) :
    y j = moveWord (plus n) (moveWord d y) j := by
  unfold moveWord plus
  rw [hd j hj]
  generalize y j=a
  fin_cases a <;> decide

theorem shift_ratio (n:ℕ) (d:Fin n→Bool) (i:Fin n)
    (hd:∀ j, j≠i → d j=false) (x y:Word n) :
    P x (moveWord d y) ≤ 16*((n:ℝ)+1)^2*P x y := by
  have h:=P_slot_ratio x y (moveWord (plus n) (moveWord d y)) i (move_residual n d i hd y)
  rw [P_even] at h
  simpa using h

theorem local_comparison (n:ℕ) (d:Fin n→Bool) (i:Fin n)
    (hd:∀ j, j≠i → d j=false) (x y:Word n) (hn:errorFactor n≤1/2) :
    P x y/4≤Q d x y ∧ Q d x y≤17*((n:ℝ)+1)^2*P x y := by
  have h:=Q_relative d x y
  simp only [Fintype.card_fin] at h
  have hR:0≤midpoint d x y:=midpoint_nonneg d x y
  change |Q d x y-midpoint d x y|≤errorFactor n*midpoint d x y at h
  have hh:=abs_le.mp h
  have hb :=mul_le_mul_of_nonneg_right hn hR
  have hp:=P_nonneg' x y
  have hs:=P_nonneg' x (moveWord d y)
  have hrs:=shift_ratio n d i hd x y
  unfold midpoint at *
  have hn1:1≤((n:ℝ)+1)^2 := by nlinarith [show 0≤(n:ℝ) by positivity]
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right hn1 hp]

theorem local_log_comparison (n:ℕ) (d:Fin n→Bool) (i:Fin n)
    (hd:∀ j, j≠i → d j=false) (x y:Word n) (hn:errorFactor n≤1/2) :
    |Real.log (Q d x y)-Real.log (P x y)|≤Real.log (17*((n:ℝ)+1)^2) := by
  have h:=local_comparison n d i hd x y hn
  have hp:=P_positive x y
  have hq:(0:ℝ)<Q d x y := (div_pos hp (by norm_num : (0:ℝ)<4)).trans_le h.1
  have he: (0:ℝ)<17*((n:ℝ)+1)^2:=by positivity
  have hl:=Real.log_le_log (div_pos hp (by norm_num : (0:ℝ)<4)) h.1
  rw [Real.log_div hp.ne' (by norm_num)] at hl
  have hu:=Real.log_le_log hq h.2
  rw [Real.log_mul he.ne' hp.ne'] at hu
  have hz : Real.log 4 ≤ Real.log (17*((n:ℝ)+1)^2) := Real.log_le_log (by norm_num) (by nlinarith [show 0≤(n:ℝ) by positivity])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma logarithmic_bound_zero :
    Tendsto (fun n:ℕ=>Real.log (17*((n:ℝ)+1)^2)/((n:ℝ)+1)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun t:ℝ=>Real.log t/t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h₂ : Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop := by
    simpa [Function.comp_def,Nat.cast_add] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  have h₃:=h₁.comp h₂
  have h₄:=tendsto_const_nhds.div_atTop h₂ (a:=Real.log 17)
  have h₅:=h₄.add (h₃.const_mul 2)
  simp only [mul_zero,add_zero] at h₅
  refine h₅.congr fun n=>?_
  have hpos : 0<(n:ℝ)+1 := by positivity
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  simp [Function.comp_def]
  ring

theorem local_log_rate_zero
    (d:(n:ℕ)→Fin (n+1)→Bool) (i:(n:ℕ)→Fin (n+1))
    (hd:∀ n j, j≠i n → d n j=false)
    (x y:(n:ℕ)→Word (n+1)) :
    Tendsto (fun n=> (Real.log (Q (d n) (x n) (y n))-Real.log (P (x n) (y n)))/((n:ℝ)+1)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n:ℕ=>Real.log (17*((n:ℝ)+2)^2)/((n:ℝ)+1)) atTop (𝓝 0) := by
    have h:=logarithmic_bound_zero.comp (tendsto_add_atTop_nat 1)
    have hd': Tendsto (fun n:ℕ=>((n:ℝ)+2)/((n:ℝ)+1)) atTop (𝓝 1) := by
      have hh : Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop := by
        simpa [Function.comp_def,Nat.cast_add] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
      have h₀:=tendsto_const_nhds.div_atTop hh (a:=(1:ℝ))
      have h₁:=(tendsto_const_nhds : Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1)).add h₀
      simp only [add_zero] at h₁
      refine h₁.congr fun n=>?_
      field_simp
      ring
    have hh:=h.mul hd'
    rw [zero_mul] at hh
    refine hh.congr fun n=>?_
    simp only [Function.comp_def,Nat.cast_add,Nat.cast_one]
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    field_simp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g:=fun n:ℕ=>Real.log (17*((n:ℝ)+2)^2)/((n:ℝ)+1))
    (Eventually.of_forall fun _=>norm_nonneg _) ?_ hb
  have he:= (errorFactor_zero.comp (tendsto_add_atTop_nat 1)).eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [he] with n hn
  rw [sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0<(n:ℝ)+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh:=local_log_comparison (n+1) (d n) (i n) (hd n) (x n) (y n) hn
  simpa only [Nat.cast_add,Nat.cast_one,show ∀ a:ℝ,a+1+1=a+2 by intro a; ring] using hh

def localRate (n:ℕ) (p:ℝ) := -Real.log p / (((n:ℝ)+1)*Real.log 4)

theorem local_exponent_iff
    (d:(n:ℕ)→Fin (n+1)→Bool) (i:(n:ℕ)→Fin (n+1))
    (hd:∀ n j, j≠i n → d n j=false) (x y:(n:ℕ)→Word (n+1)) (c:ℝ) :
    Tendsto (fun n=>localRate n (Q (d n) (x n) (y n))) atTop (𝓝 c) ↔
      Tendsto (fun n=>localRate n (P (x n) (y n))) atTop (𝓝 c) := by
  have hz := (local_log_rate_zero d i hd x y).neg.div_const (Real.log 4)
  rw [neg_zero,zero_div] at hz
  have hdiff : Tendsto (fun n=>localRate n (Q (d n) (x n) (y n))-localRate n (P (x n) (y n))) atTop (𝓝 0) := by
    refine hz.congr fun n=>?_
    unfold localRate
    have hn : (n:ℝ)+1≠0 := by positivity
    have hl : Real.log 4≠0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp [hn,hl]
    ring
  constructor
  · intro h
    simpa using h.sub hdiff
  · intro h
    simpa using hdiff.add h

#print axioms local_exponent_iff
#print axioms local_log_rate_zero
#print axioms P_positive
#print axioms shift_ratio
#print axioms local_comparison
#print axioms local_log_comparison
end FractalSwitch
