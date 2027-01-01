import FractalTimeCLT
import FractalIIDMoments
noncomputable section
open Finset Classical MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace FractalTimeCLT
open FractalEmpirical FractalIIDMoments
variable {V:Type*} [Fintype V] [DecidableEq V]
section ProductProfile

def logStandard (p E:V→ℝ):V→ℝ:=
  fun i=>(Real.log |E i|-mean p (fun j=>Real.log |E j|))/
    Real.sqrt (variance p (fun j=>Real.log |E j|))

theorem logStandard_mean (p E:V→ℝ) (hs:∑ i,p i=1):
    ∑ i,p i*logStandard p E i=0 := by
  unfold logStandard
  simp_rw [←mul_div_assoc,←Finset.sum_div]
  rw [centered_mean_zero p _ hs,zero_div]

theorem logStandard_second (p E:V→ℝ)
    (hv:0<variance p (fun j=>Real.log |E j|)):
    ∑ i,p i*(logStandard p E i)^2=1 := by
  unfold logStandard
  simp_rw [div_pow,←mul_div_assoc,←Finset.sum_div]
  rw [Real.sq_sqrt hv.le]
  change variance p (fun j=>Real.log |E j|)/variance p (fun j=>Real.log |E j|)=1
  exact div_self hv.ne'

def logThreshold (p E:V→ℝ) (T c u:ℝ) (n:ℕ):ℝ :=
  (Real.log u-Real.log T-Real.log c-(n:ℝ)*mean p (fun j=>Real.log |E j|))/
    (Real.sqrt n*Real.sqrt (variance p (fun j=>Real.log |E j|)))

theorem product_threshold_iff (p E:V→ℝ) (hv:0<variance p (fun j=>Real.log |E j|))
    (T c u:ℝ) (hT:0<T) (hc:0<c) (hu:0<u)
    (n:ℕ) (hn:0<n) (w:Fin n→V) (he:∀ i,E (w i)≠0):
    T*c*|(∏ i,E (w i))|≤u ↔ standardizedSum (logStandard p E) n w≤logThreshold p E T c u n := by
  let σ:=Real.sqrt (variance p (fun j=>Real.log |E j|))
  let μ:=mean p (fun j=>Real.log |E j|)
  have hσ:0<σ:=Real.sqrt_pos.2 hv
  have hN:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hprod:0 < |(∏ i,E (w i))|:=abs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _=>he i)
  rw [←Real.log_le_log_iff (by positivity:0<T*c*|(∏ i,E (w i))|) hu,
    Real.log_mul (mul_ne_zero hT.ne' hc.ne') hprod.ne',Real.log_mul hT.ne' hc.ne',
    Finset.abs_prod,Real.log_prod (fun i _=>(abs_pos.mpr (he i)).ne')]
  unfold standardizedSum logStandard logThreshold
  rw [←Finset.sum_div,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ ↔ (Real.sqrt n)⁻¹*(((∑ i,Real.log |E (w i)|)-n*μ)/σ)≤
      (Real.log u-Real.log T-Real.log c-n*μ)/(Real.sqrt n*σ)
  rw [show (Real.sqrt (n:ℝ))⁻¹*(((∑ i,Real.log |E (w i)|)-n*μ)/σ) =
     ((∑ i,Real.log |E (w i)|)-n*μ)/(Real.sqrt n*σ) by field_simp]
  rw [div_le_div_iff_of_pos_right (mul_pos hN hσ)]
  constructor <;> intro h <;> linarith

/-- Nonzero spectral words give exactly the finite iid logarithmic CLT
 event, including arbitrary depth-dependent positive normalization. Zero
 base energies are allowed if they carry zero visible probability. -/
theorem log_product_CDF (p E:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hv:0<variance p (fun j=>Real.log |E j|))
    (he:∀ i,p i≠0→E i≠0) (T c u:ℕ→ℝ)
    (hT:∀ n,0<T n) (hc:∀ n,0<c n) (hu:∀ n,0<u n)
    (z:ℝ) (ht:Tendsto (fun n=>logThreshold p E (T n) (c n) (u n) n) atTop (𝓝 z)):
    Tendsto (fun n=>∑ w:Fin n→V,if T n*c n*|(∏ i,E (w i))|≤u n then prob p w else 0)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic z)).toReal)) := by
  have h:=wordProb_CDF_moving p (logStandard p E) hp hs (logStandard_mean p E hs)
      (logStandard_second p E hv) (fun n=>logThreshold p E (T n) (c n) (u n) n) z ht
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply sum_congr rfl
  intro w hw
  by_cases hzero:prob p w=0
  · simp [hzero]
  · have hE (i:Fin n):E (w i)≠0:=he _ (Finset.prod_ne_zero_iff.mp hzero i (mem_univ i))
    have hiff:=product_threshold_iff p E hv (T n) (c n) (u n) (hT n) (hc n) (hu n) n hn w hE
    simp [hiff]

theorem product_shell_zero (p E:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hv:0<variance p (fun j=>Real.log |E j|))
    (he:∀ i,p i≠0→E i≠0) (T c u v:ℕ→ℝ)
    (hT:∀ n,0<T n) (hc:∀ n,0<c n) (hu:∀ n,0<u n) (hv':∀ n,0<v n)
    (huv:∀ n,u n≤v n) (z:ℝ)
    (ht1:Tendsto (fun n=>logThreshold p E (T n) (c n) (u n) n) atTop (𝓝 z))
    (ht2:Tendsto (fun n=>logThreshold p E (T n) (c n) (v n) n) atTop (𝓝 z)):
    Tendsto (fun n=>∑ w:Fin n→V,
      if u n<T n*c n*|(∏ i,E (w i))|∧T n*c n*|(∏ i,E (w i))|<v n then prob p w else 0)
      atTop (𝓝 0) := by
  have h1:=log_product_CDF p E hp hs hv he T c u hT hc hu z ht1
  have h2:=log_product_CDF p E hp hs hv he T c v hT hc hv' z ht2
  have hdiff:=h2.sub h1
  rw [sub_self] at hdiff
  apply squeeze_zero _ _ hdiff
  · intro n
    apply sum_nonneg
    intro w hw
    split_ifs
    · exact prob_nonneg p hp w
    · exact le_rfl
  · intro n
    rw [←sum_sub_distrib]
    apply sum_le_sum
    intro w hw
    let b:=T n*c n*|(∏ i,E (w i))|
    have hnon:=prob_nonneg p hp w
    change (if u n<b∧b<v n then prob p w else 0)≤
      (if b≤v n then prob p w else 0)-(if b≤u n then prob p w else 0)
    by_cases h:b≤u n
    · have h':b≤v n:=h.trans (huv n)
      simp [h,h',not_lt_of_ge]
    · by_cases h':b<v n
      · have h'':b≤v n:=h'.le
        simp [h,h',h'',lt_of_not_ge]
      · by_cases h'':b≤v n <;> simp [h,h',h'',hnon]

/-- The critical logarithmic observation clock, with arbitrary positive
spectral normalization c(n) and a Gaussian shift s. -/
def criticalClock (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ):ℝ:=
  Real.exp (-(n:ℝ)*mean p (fun j=>Real.log |E j|) +
    s*Real.sqrt (variance p (fun j=>Real.log |E j|))*Real.sqrt n-Real.log (c n))

theorem critical_logThreshold (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ)
    (hn:0<n) (hv:0<variance p (fun j=>Real.log |E j|)) (u:ℝ):
    logThreshold p E (criticalClock p E c s n) (c n) u n =
      -s+Real.log u/(Real.sqrt n*Real.sqrt (variance p (fun j=>Real.log |E j|))) := by
  unfold logThreshold criticalClock
  rw [Real.log_exp]
  have hN:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hσ:=Real.sqrt_pos.2 hv
  field_simp
  ring

theorem critical_threshold_limit (p E:V→ℝ) (c u:ℕ→ℝ) (s:ℝ)
    (hv:0<variance p (fun j=>Real.log |E j|))
    (hu:Tendsto (fun n=>Real.log (u n)/Real.sqrt n) atTop (𝓝 0)):
    Tendsto (fun n=>logThreshold p E (criticalClock p E c s n) (c n) (u n) n)
      atTop (𝓝 (-s)) := by
  have h:=hu.div_const (Real.sqrt (variance p (fun j=>Real.log |E j|)))
  rw [zero_div] at h
  have h':=h.const_add (-s)
  rw [add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [critical_logThreshold p E c s n hn hv]
  ring

theorem quarter_width_ratio : Tendsto (fun n:ℕ=>Real.sqrt (Real.sqrt n)/Real.sqrt n) atTop (𝓝 0) := by
  have h:=tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0:0<Real.sqrt (Real.sqrt (n:ℝ)):=Real.sqrt_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))
  change (Real.sqrt (Real.sqrt (n:ℝ)))⁻¹=Real.sqrt (Real.sqrt (n:ℝ))/Real.sqrt (n:ℝ)
  field_simp
  nlinarith [Real.sq_sqrt (Real.sqrt_nonneg (n:ℝ))]

theorem critical_slow_mass (p E:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hv:0<variance p (fun j=>Real.log |E j|))
    (he:∀ i,p i≠0→E i≠0) (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ):
    Tendsto (fun n=>∑ w:Fin n→V,
      if criticalClock p E c s n*c n*|(∏ i,E (w i))|≤Real.exp (-(Real.sqrt (Real.sqrt n))) then prob p w else 0)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
  apply log_product_CDF p E hp hs hv he _ c _ (fun _=>Real.exp_pos _) hc (fun _=>Real.exp_pos _)
  apply critical_threshold_limit p E c _ s hv
  simp_rw [Real.log_exp,neg_div]
  simpa using quarter_width_ratio.neg

theorem critical_shell_mass (p E:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hv:0<variance p (fun j=>Real.log |E j|))
    (he:∀ i,p i≠0→E i≠0) (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ):
    Tendsto (fun n=>∑ w:Fin n→V,
      if Real.exp (-(Real.sqrt (Real.sqrt n)))<criticalClock p E c s n*c n*|(∏ i,E (w i))|∧
           criticalClock p E c s n*c n*|(∏ i,E (w i))|<Real.exp (Real.sqrt (Real.sqrt n)) then prob p w else 0)
      atTop (𝓝 0) := by
  apply product_shell_zero p E hp hs hv he _ c _ _ (fun _=>Real.exp_pos _) hc
      (fun _=>Real.exp_pos _) (fun _=>Real.exp_pos _) (fun n=>Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg (Real.sqrt (n:ℝ))])) (-s)
  · apply critical_threshold_limit p E c _ s hv
    simp_rw [Real.log_exp,neg_div]
    simpa using quarter_width_ratio.neg
  · apply critical_threshold_limit p E c _ s hv
    simpa only [Real.log_exp] using quarter_width_ratio

end ProductProfile
#print axioms quarter_width_ratio
#print axioms critical_slow_mass
#print axioms critical_shell_mass
#print axioms product_shell_zero
#print axioms critical_logThreshold
#print axioms critical_threshold_limit
#print axioms logStandard_mean
#print axioms logStandard_second
#print axioms product_threshold_iff
#print axioms log_product_CDF
end FractalTimeCLT
