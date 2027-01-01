import FractalFiniteInfoRenyiBounds
import FractalFiniteInfoRenyiProb
import FractalOverlapScale
set_option maxHeartbeats 700000
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalFiniteInfoEntropy
open FractalPairEntropy FractalPurity FractalOverlap

lemma logDepth_pos (n:ℕ):0<Real.log (nreal n):=Real.log_pos (nreal_gt_one n)
lemma logDepth_top:Tendsto (fun n=>Real.log (nreal n)) atTop atTop:=Real.tendsto_log_atTop.comp nreal_atTop
lemma logDepth_div_const (C:ℝ):Tendsto (fun n=>C/Real.log (nreal n)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop logDepth_top

lemma bad_purity_prob {Ω:Type*} [MeasurableSpace Ω] (ν:Measure Ω) [IsProbabilityMeasure ν]
    (P:ℕ→Ω→ℝ) (d C ε:ℝ) (hε:0<ε) (hC:0≤C)
    (hp:∀ n,Integrable (P n) ν) (hn:∀ n x,0≤P n x)
    (hmean:∀ᶠ n in atTop,∫ x,P n x ∂ν≤C*Real.exp (-d*Real.log (nreal n))):
    Tendsto (fun n=>ν.real {x|Real.exp (-(d-ε)*Real.log (nreal n))≤P n x}) atTop (𝓝 0):=by
  have ht:Tendsto (fun n=>Real.exp (-ε*Real.log (nreal n))) atTop (𝓝 0):=by
    have he:Tendsto (fun n=>ε*Real.log (nreal n)) atTop atTop:=logDepth_top.const_mul_atTop hε
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp he |>.congr (fun n=>by simp [Function.comp_def,neg_mul])
  apply squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) _ (by simpa using ht.const_mul C)
  · filter_upwards [hmean] with n hm
    have h:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hn n)) (hp n) (Real.exp (-(d-ε)*Real.log (nreal n)))
    have he:Real.exp (-(d-ε)*Real.log (nreal n))*(C*Real.exp (-ε*Real.log (nreal n)))=C*Real.exp (-d*Real.log (nreal n)):=by
      rw [←mul_assoc,mul_comm (Real.exp _) C,mul_assoc,←Real.exp_add]
      congr 2; ring
    have hh:=h.trans hm
    rw [←he] at hh
    have hz:=le_of_mul_le_mul_left hh (Real.exp_pos (-(d-ε)*Real.log (nreal n)))
    simpa only [Measure.real,neg_mul] using hz

variable {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,DecidableEq (S n)] [∀ n,Nonempty (S n)]
    [∀ n,Fintype (R n)] [∀ n,DecidableEq (R n)] [∀ n,Nonempty (R n)]
    {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem low_renyi_probability_expectation (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:(n:ℕ)→S n→ℝ) (F:(n:ℕ)→R n→ℝ)
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ)
    (f:(n:ℕ)→S n→I) (g:(n:ℕ)→R n→J) (T:ℕ→ℝ)
    (α d C w0:ℝ) (hα:0<α) (hlt:α<1) (hd:0≤d) (hC:0≤C) (hw0:0<w0)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (hf:∀ n i,0<partMass (a n) (f n) i) (hg:∀ n j,0<partMass (b n) (g n) j)
    (i:I) (j:J) (hw:∀ᶠ n in atTop,w0≤partMass (a n) (f n) i*partMass (b n) (g n) j)
    (hupper:∀ᶠ n in atTop,renyi (fun k=>Complex.normSq (a n k)) α≤d*Real.log (nreal n)+C)
    (hfast:∀ ε>0,Tendsto (fun n=>ν.real {v|Real.exp (-(d-ε)*Real.log (nreal n))≤
      (purity (E n) (F n) (partAmp (a n) (f n) i) (partAmp (b n) (g n) j) (T n*v)).re}) atTop (𝓝 0))
    (hm:∀ n,Measurable (fun v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α)):
    let H:=fun n v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α/Real.log (nreal n)
    TendstoInMeasure ν H atTop (fun _=>d) ∧ Tendsto (fun n=>∫ v,H n v ∂ν) atTop (𝓝 d):=by
  dsimp only
  let H:=fun n v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α/Real.log (nreal n)
  have hpos (n:ℕ) (v:ℝ):0≤H n v:=div_nonneg
    (pureRenyi_nonneg _ _ _ _ _ α (ha n) (hb n) hα hlt.ne) (logDepth_pos n).le
  have hup:∀ᶠ n in atTop,∀ v,H n v≤d+C/Real.log (nreal n):=by
    filter_upwards [hupper] with n hn
    intro v
    dsimp [H]
    apply (div_le_iff₀ (logDepth_pos n)).2
    calc
      _ ≤ _ :=pureRenyi_upper _ _ _ _ _ α (ha n) (hb n) hα hlt.ne
      _ ≤ _ :=hn.trans_eq (by field_simp [(logDepth_pos n).ne'])
  have hP:TendstoInMeasure ν H atTop (fun _=>d):=by
    apply tendstoInMeasure_iff_measureReal_norm.2
    intro ε hε
    have hε4:0<ε/4:=by positivity
    have hl:Tendsto (fun n=> (Real.log w0/(1-α))/Real.log (nreal n)) atTop (𝓝 0):=logDepth_div_const _
    have hu:=logDepth_div_const C
    have hbound:∀ᶠ n in atTop,ν.real {v|ε≤‖H n v-d‖}≤
        ν.real {v|Real.exp (-(d-ε/4)*Real.log (nreal n))≤
          (purity (E n) (F n) (partAmp (a n) (f n) i) (partAmp (b n) (g n) j) (T n*v)).re}:=by
      filter_upwards [hup,hw,hl.eventually (eventually_gt_nhds (show -(ε/4)<0 by linarith)),
        hu.eventually (eventually_lt_nhds hε4)] with n hnu hnw hnL hnU
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro v hv
      by_contra! hnot
      have hPpos:0<(purity (E n) (F n) (partAmp (a n) (f n) i) (partAmp (b n) (g n) j) (T n*v)).re:=by
        rw [←pureMoment_two]
        exact pureMoment_pos _ _ _ _ _ _ (partAmp_norm _ _ _ (hf n i)) (partAmp_norm _ _ _ (hg n j))
      have hnot' : (purity (E n) (F n) (partAmp (a n) (f n) i) (partAmp (b n) (g n) j) (T n*v)).re < Real.exp (-(d-ε/4)*Real.log (nreal n)):=not_le.mp hnot
      have hll:=Real.log_lt_log hPpos hnot'
      rw [Real.log_exp] at hll
      have hlog:=Real.log_le_log hw0 hnw
      have hlow:=pureRenyi_fast_rectangle (E n) (F n) (a n) (b n) (T n*v) α (f n) (g n) (ha n) (hb n) (hf n) (hg n) hα hlt i j
      have hlt':d-ε/2<H n v:=by
        apply (lt_div_iff₀ (logDepth_pos n)).2
        rw [lt_div_iff₀ (logDepth_pos n)] at hnL
        have hnL': -(ε/4)*Real.log (nreal n) <
            Real.log (partMass (a n) (f n) i*partMass (b n) (g n) j)/(1-α):=
          hnL.trans_le (div_le_div_of_nonneg_right hlog (sub_nonneg.mpr hlt.le))
        change (d-ε/2)*Real.log (nreal n)<pureRenyi (E n) (F n) (a n) (b n) (T n*v) α
        nlinarith
      have hhi':H n v<d+ε/4:=(hnu v).trans_lt (by linarith)
      change ε≤‖H n v-d‖ at hv
      rw [Real.norm_eq_abs] at hv
      exact not_lt_of_ge hv (abs_lt.2 ⟨by linarith,by linarith⟩)
    exact squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) hbound (hfast (ε/4) hε4)
  refine ⟨hP,?_⟩
  apply bounded_probability_expectation ν H d (d+1) (fun n=>(hm n).div_const _)
  · filter_upwards [hup,(logDepth_div_const C).eventually (eventually_lt_nhds zero_lt_one)] with n hn hC'
    intro v
    exact abs_le.2 ⟨by linarith [hpos n v],by linarith [hn v]⟩
  · exact hP

#print axioms bad_purity_prob
#print axioms low_renyi_probability_expectation
end FractalFiniteInfoEntropy
