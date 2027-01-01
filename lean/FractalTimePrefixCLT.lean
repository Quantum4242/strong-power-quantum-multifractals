import FractalTimePrefixSector

/-! A fixed retained prefix changes the standardized log threshold by
a vanishing offset. Every fixed nonzero prefix energy has the same
asymptotic fast-sector probability. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Classical Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix ComplexConjugate Topology ENNReal
namespace FractalTimeGrouping
open FractalProduct FractalEmpirical FractalTimeCLT FractalIIDMoments
variable {V:Type*} [Fintype V] [DecidableEq V]

def fixedPrefixThreshold (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (m:ℕ) (d:ℝ) (n:ℕ):ℝ :=
  logThreshold p E (criticalClock p E c s (m+n)) (c (m+n)*|d|)
    (Real.exp (Real.sqrt (Real.sqrt (m+n)))) n

lemma sqrt_fixed_add_ratio (m:ℕ) :
    Tendsto (fun n:ℕ=>sqrt ((m+n:ℕ):ℝ)/sqrt n) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h:= (hinv.const_mul (m:ℝ)).add_const 1
  rw [mul_zero,zero_add] at h
  have h':=h.sqrt
  rw [Real.sqrt_one] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [←Real.sqrt_div (by positivity : 0≤((m+n:ℕ):ℝ))]
  congr 1
  push_cast
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp

lemma quarter_fixed_add_ratio (m:ℕ) :
    Tendsto (fun n:ℕ=>sqrt (sqrt ((m+n:ℕ):ℝ))/sqrt n) atTop (𝓝 0) := by
  have h:=quarter_width_ratio.comp (show Tendsto (fun n:ℕ=>m+n) atTop atTop from by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat m)
  have h' := h.mul (sqrt_fixed_add_ratio m)
  simp only [zero_mul] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  have hh : sqrt ((m+n:ℕ):ℝ)≠0 := by positivity
  field_simp

lemma fixed_prefix_threshold_eq (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (m:ℕ) (d:ℝ) (n:ℕ)
    (hn:0<n) (hd:d≠0) (hc:∀ k,0<c k) (hv:0<variance p (fun j=>Real.log |E j|)) :
    fixedPrefixThreshold p E c s m d n =
      (sqrt (sqrt ((m+n:ℕ):ℝ))/sqrt n) / sqrt (variance p (fun j=>Real.log |E j|)) +
      ((m:ℝ)*mean p (fun j=>Real.log |E j|)-Real.log |d|) * (sqrt n)⁻¹ /
        sqrt (variance p (fun j=>Real.log |E j|)) -
      s*(sqrt ((m+n:ℕ):ℝ)/sqrt n) := by
  unfold fixedPrefixThreshold logThreshold criticalClock
  rw [Real.log_exp,Real.log_exp,Real.log_mul (hc _).ne' (abs_pos.mpr hd).ne']
  push_cast
  have hN : (sqrt (n:ℝ))≠0 := by positivity
  have hσ : sqrt (variance p (fun j=>Real.log |E j|))≠0 := (sqrt_pos.2 hv).ne'
  field_simp
  ring

theorem fixed_prefix_threshold_limit (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (m:ℕ) (d:ℝ)
    (hd:d≠0) (hc:∀ k,0<c k) (hv:0<variance p (fun j=>Real.log |E j|)) :
    Tendsto (fixedPrefixThreshold p E c s m d) atTop (𝓝 (-s)) := by
  let σ:=sqrt (variance p (fun j=>Real.log |E j|))
  have hinv : Tendsto (fun n:ℕ=>(sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ht := (((quarter_fixed_add_ratio m).div_const σ).add
    ((hinv.const_mul ((m:ℝ)*mean p (fun j=>Real.log |E j|)-Real.log |d|)).div_const σ)).sub
      ((sqrt_fixed_add_ratio m).const_mul s)
  simp only [zero_div,mul_zero,zero_add,mul_one,zero_sub] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (fixed_prefix_threshold_eq p E c s m d n hn hd hc hv).symm

lemma product_threshold_ge_iff (p E:V→ℝ) (hv:0<variance p (fun j=>Real.log |E j|))
    (T c u:ℝ) (hT:0<T) (hc:0<c) (hu:0<u)
    (n:ℕ) (hn:0<n) (w:Fin n→V) (he:∀ i,E (w i)≠0):
    u≤T*c*|(∏ i,E (w i))| ↔ logThreshold p E T c u n≤standardizedSum (logStandard p E) n w := by
  let σ:=Real.sqrt (variance p (fun j=>Real.log |E j|))
  let μ:=mean p (fun j=>Real.log |E j|)
  have hσ:0<σ:=Real.sqrt_pos.2 hv
  have hN:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hprod:0 < |(∏ i,E (w i))|:=abs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _=>he i)
  rw [←Real.log_le_log_iff hu (by positivity:0<T*c*|(∏ i,E (w i))|),
    Real.log_mul (mul_ne_zero hT.ne' hc.ne') hprod.ne',Real.log_mul hT.ne' hc.ne',
    Finset.abs_prod,Real.log_prod (fun i _=>(abs_pos.mpr (he i)).ne')]
  unfold standardizedSum logStandard logThreshold
  rw [←Finset.sum_div,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ ↔ (Real.log u-Real.log T-Real.log c-n*μ)/(Real.sqrt n*σ)≤
    (Real.sqrt n)⁻¹*(((∑ i,Real.log |E (w i)|)-n*μ)/σ)
  rw [show (Real.sqrt (n:ℝ))⁻¹*(((∑ i,Real.log |E (w i)|)-n*μ)/σ) =
     ((∑ i,Real.log |E (w i)|)-n*μ)/(Real.sqrt n*σ) by field_simp]
  rw [div_le_div_iff_of_pos_right (mul_pos hN hσ)]
  constructor <;> intro h <;> linarith

theorem fixed_prefix_fast_mass (p E:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hv:0<variance p (fun j=>Real.log |E j|)) (he:∀ i,E i≠0)
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ) (m:ℕ) (d:ℝ) (hd:d≠0) :
    Tendsto (fun n=>∑ w:Fin n→V,if exp (sqrt (sqrt (m+n:ℕ)))≤
      criticalClock p E c s (m+n)*c (m+n)*|d*(∏ i,E (w i))| then prob p w else 0)
      atTop (𝓝 ((gaussianReal 0 1 (Iic s)).toReal)) := by
  let f : V→ℝ:=fun i=> -logStandard p E i
  have h0:∑ i,p i*f i=0 := by simp only [f,mul_neg,sum_neg_distrib,logStandard_mean p E hs,neg_zero]
  have h1:∑ i,p i*(f i)^2=1 := by simpa [f] using logStandard_second p E hv
  have ht := (fixed_prefix_threshold_limit p E c s m d hd hc hv).neg
  simp only [neg_neg] at ht
  have h:=wordProb_CDF_moving p f hp hs h0 h1 _ s ht
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply sum_congr rfl
  intro w _
  have hst:standardizedSum f n w= -standardizedSum (logStandard p E) n w := by
    unfold standardizedSum f
    rw [sum_neg_distrib,mul_neg]
  simp only [hst,neg_le_neg_iff]
  unfold fixedPrefixThreshold
  have hiff:=product_threshold_ge_iff p E hv (criticalClock p E c s (m+n))
    (c (m+n)*|d|) (exp (sqrt (sqrt (m+n:ℕ))))
    (exp_pos _) (mul_pos (hc _) (abs_pos.mpr hd)) (exp_pos _) n hn w (fun i=>he _)
  have hiff' : logThreshold p E (criticalClock p E c s (m+n)) (c (m+n)*|d|)
      (exp (sqrt (sqrt ((m:ℝ)+n)))) n≤standardizedSum (logStandard p E) n w ↔
      exp (sqrt (sqrt (m+n:ℕ)))≤ criticalClock p E c s (m+n)*c (m+n)*|d*(∏ i,E (w i))| := by
    rw [←Nat.cast_add,←hiff,abs_mul]
    ring_nf
  simp only [hiff']

#print axioms fixed_prefix_threshold_limit
#print axioms fixed_prefix_fast_mass
end FractalTimeGrouping
