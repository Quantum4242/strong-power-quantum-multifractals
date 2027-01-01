import FractalTimeLawSmooth
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
noncomputable section
open Finset Classical MeasureTheory Filter
open scoped BigOperators Topology ENNReal ContDiff
namespace FractalArithmetic

theorem lpNorm_two_sqrt (f:ℝ→ℝ) (hf:AEStronglyMeasurable f volume):
    lpNorm f 2 volume=Real.sqrt (∫ x,f x^2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf,Real.sqrt_eq_rpow]
  norm_num [ENNReal.toReal_ofNat,Real.rpow_natCast,Real.norm_eq_abs,sq_abs]

theorem square_diff_bound (x y δ:ℝ) (hδ:0<δ) :
    |x^2-y^2|≤δ*x^2+(1+δ⁻¹)*(x-y)^2 := by
  have hd:0≤(x-y)^2:=sq_nonneg _
  have h := sq_nonneg (δ*|x|-|x-y|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at h
  have h' : 2*|x| *|x-y|≤δ*x^2+δ⁻¹*(x-y)^2 := by
    have hh:δ*(δ*x^2+δ⁻¹*(x-y)^2)=δ^2*x^2+(x-y)^2:=by field_simp
    have hh' : δ*(2*|x| *|x-y|)≤δ*(δ*x^2+δ⁻¹*(x-y)^2):=by rw [hh]; nlinarith
    exact le_of_mul_le_mul_left hh' hδ 
  calc
    _=|2*x*(x-y)-(x-y)^2|:=by ring_nf
    _≤|2*x*(x-y)|+|(x-y)^2|:=abs_sub _ _
    _=2*|x| *|x-y|+(x-y)^2:=by rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg hd]
    _≤_:=by linarith

theorem positive_smooth_probability_approx (f:ℝ→ℝ) (hf:Integrable f)
    (hn:∀ t,0≤f t) (hs:∫ t,f t=1) (ε:ℝ) (hε:0<ε):
    ∃ g:ℝ→ℝ,HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ Integrable g ∧
      (∀ t,0≤g t) ∧ (∫ t,g t=1) ∧ (∫ t,|f t-g t|)<ε := by
  let δ:=min (ε/8) (1/4)
  have hδ:0<δ:=lt_min (by positivity) (by norm_num)
  have hδ4:δ≤1/4:=min_le_right _ _
  have hδε:δ≤ε/8:=min_le_left _ _
  let h:ℝ→ℝ:=fun t=>Real.sqrt (f t)
  have hh_sq:∀ t,h t^2=f t:=fun t=>Real.sq_sqrt (hn t)
  have hhm : AEStronglyMeasurable h volume:=Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hhLp:MemLp h 2 volume:=(memLp_two_iff_integrable_sq hhm).mpr (hf.congr (ae_of_all _ fun t=>(hh_sq t).symm))
  obtain ⟨k,hkc,hkd,happrox⟩:=hhLp.exist_eLpNorm_sub_le (by simp) (by norm_num) (show 0<δ^2 by positivity)
  have hks:HasCompactSupport (fun t=>k t^2):=by
    convert hkc.mul_right (f':=k) using 1
    funext t
    simp [pow_two]
  have hki : Integrable (fun t=>k t^2):=(hkd.continuous.pow 2).integrable_of_hasCompactSupport hks
  have hkLp:MemLp k 2 volume:=(memLp_two_iff_integrable_sq hkd.continuous.aestronglyMeasurable).mpr hki
  have hdiffLp:=hhLp.sub hkLp
  have hdiffnorm : lpNorm (h-k) 2 volume≤δ^2:=by
    unfold lpNorm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top happrox).trans_eq (ENNReal.toReal_ofReal (sq_nonneg _))
  rw [lpNorm_two_sqrt _ hdiffLp.aestronglyMeasurable] at hdiffnorm
  change Real.sqrt (∫ t,(h t-k t)^2)≤δ^2 at hdiffnorm
  have hdiffi:Integrable (fun t=>(h t-k t)^2):=hdiffLp.integrable_sq
  have hdiff: (∫ t,(h t-k t)^2)≤δ^4 := by
    have hnon : 0≤∫ t,(h t-k t)^2:=integral_nonneg fun t=>sq_nonneg _
    rw [←Real.sq_sqrt hnon]
    simpa only [show (δ^2)^2=δ^4 by ring] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiffnorm 2
  let l:=fun t=>k t^2
  have hi : Integrable l:=hki
  have herror : (∫ t,|f t-l t|)≤3*δ:=by
    calc
      _≤∫ t,δ*f t+(1+δ⁻¹)*(h t-k t)^2:=by
        apply integral_mono (hf.sub hi).abs ((hf.const_mul δ).add (hdiffi.const_mul (1+δ⁻¹)))
        intro t
        change |f t-l t|≤δ*f t+(1+δ⁻¹)*(h t-k t)^2
        rw [←hh_sq t]
        exact square_diff_bound (h t) (k t) δ hδ
      _ =δ+(1+δ⁻¹)*∫ t,(h t-k t)^2:=by
        rw [integral_add (hf.const_mul δ) (hdiffi.const_mul (1+δ⁻¹)),integral_const_mul,integral_const_mul,hs,mul_one]
      _≤δ+(1+δ⁻¹)*δ^4:=by
        gcongr
      _≤3*δ:=by
        have hh: (1+δ⁻¹)*δ^4=δ^4+δ^3:=by field_simp <;> ring
        rw [hh]
        have h1:δ≤1:=by linarith
        have hpow : δ^3≤δ := by nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr h1),mul_nonneg hδ.le (sub_nonneg.mpr h1)]
        have hpow' : δ^4≤δ := by nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr h1),mul_nonneg (pow_nonneg hδ.le 3) (sub_nonneg.mpr h1),mul_nonneg hδ.le (sub_nonneg.mpr h1)]
        linarith
  let m:=∫ t,l t
  have hmerr:|1-m|≤3*δ:=by
    calc
      _=|∫ t,f t-l t|:=by rw [integral_sub hf hi,hs]
      _≤∫ t,|f t-l t|:=by simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm (f:=fun t=>f t-l t))
      _≤_:=herror
  have hm:0<m:=by
    have hh:=le_abs_self (1-m)
    linarith
  let g:=fun t=>m⁻¹*l t
  have hgi: Integrable g:=hi.const_mul _
  have hgint:∫ t,g t=1:=by unfold g; rw [integral_const_mul]; exact inv_mul_cancel₀ hm.ne'
  have hgl:∫ t,|l t-g t|=|m-1|:=by
    have hl:∀ t,0≤l t:=fun t=>sq_nonneg _
    have hh (t:ℝ): |l t-g t|=|1-m⁻¹| *l t:=by
      rw [show l t-g t=(1-m⁻¹)*l t by unfold g; ring,abs_mul,abs_of_nonneg (hl t)]
    simp_rw [hh,integral_const_mul]
    change |1-m⁻¹| *m=_
    calc
      _=|(1-m⁻¹)*m|:=by rw [abs_mul,abs_of_pos hm]
      _=_:=by rw [show (1-m⁻¹)*m=m-1 by field_simp]
  have hgs:HasCompactSupport g:=by
    change HasCompactSupport ((fun _=>m⁻¹)*l)
    exact hks.mul_left
  refine ⟨g,hgs,contDiff_const.mul (hkd.pow 2),hgi,
    fun t=>mul_nonneg (inv_nonneg.mpr hm.le) (sq_nonneg _),hgint,?_⟩
  calc
    _≤∫ t,|f t-l t|+|l t-g t|:=integral_mono (hf.sub hgi).abs ((hf.sub hi).abs.add (hi.sub hgi).abs) (fun t=>abs_sub_le _ _ _)
    _=(∫ t,|f t-l t|)+|m-1|:=by
      have hfi:Integrable (fun t=>|f t-l t|):=(hf.sub hi).abs
      have hli:Integrable (fun t=>|l t-g t|):=(hi.sub hgi).abs
      rw [integral_add hfi hli,hgl]
    _≤6*δ:=by rw [abs_sub_comm m 1]; linarith
    _<ε:=by linarith

#print axioms square_diff_bound
#print axioms positive_smooth_probability_approx
end FractalArithmetic
