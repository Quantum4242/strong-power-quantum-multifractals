import FractalFiniteInfoRenyiLimits
set_option maxHeartbeats 700000
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalFiniteInfoEntropy
open FractalPairEntropy FractalPurity FractalOverlap

lemma real_clock_tail (ν:Measure ℝ) [IsProbabilityMeasure ν]:
    Tendsto (fun m:ℕ=>ν.real {x | (m:ℝ)< |x|}) atTop (𝓝 0):=by
  let A:=fun m:ℕ=>{x : ℝ | (m:ℝ)< |x|}
  have he:⋂ m,A m=∅:=by
    ext x
    simp only [mem_iInter,mem_empty_iff_false,iff_false]
    push_neg
    obtain ⟨n,hn⟩:=exists_nat_ge |x|
    exact ⟨n,not_lt.mpr hn⟩
  have h:=tendsto_measure_iInter_atTop (μ:=ν) (s:=A)
    (fun _=>(measurableSet_lt measurable_const (by fun_prop : Measurable (fun x:ℝ=>|x|))).nullMeasurableSet)
    (fun m n h x hx=>by
      change (n:ℝ)< |x| at hx
      change (m:ℝ)< |x|
      exact lt_of_le_of_lt (by exact_mod_cast h) hx)
    ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at h
  simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

variable {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,DecidableEq (S n)] [∀ n,Nonempty (S n)]
    [∀ n,Fintype (R n)] [∀ n,DecidableEq (R n)] [∀ n,Nonempty (R n)]
    {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The high-order branch needs just one positive-mass coherent rectangle.
Tightness applies to every probability timing law, not only compact support. -/
theorem high_renyi_probability_expectation (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:(n:ℕ)→S n→ℝ) (F:(n:ℕ)→R n→ℝ)
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ)
    (f:(n:ℕ)→S n→I) (g:(n:ℕ)→R n→J) (T:ℕ→ℝ)
    (α d C w0:ℝ) (hα:1<α) (hd:0≤d) (hC:0≤C) (hw0:0<w0)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (hf:∀ n i,0<partMass (a n) (f n) i) (hg:∀ n j,0<partMass (b n) (g n) j)
    (i:I) (j:J) (hw:∀ᶠ n in atTop,w0≤partMass (a n) (f n) i*partMass (b n) (g n) j)
    (hupper:∀ᶠ n in atTop,renyi (fun k=>Complex.normSq (a n k)) α≤d*Real.log (nreal n)+C)
    (hslow:∀ B:ℕ,∀ᶠ n in atTop,∀ v:ℝ,|v|≤B→∀ x y,f n x=i → g n y=j →
      |E n x*F n y*(T n*v)|≤1/8)
    (hm:∀ n,Measurable (fun v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α)):
    let H:=fun n v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α/Real.log (nreal n)
    TendstoInMeasure ν H atTop (fun _=>0) ∧ Tendsto (fun n=>∫ v,H n v ∂ν) atTop (𝓝 0):=by
  dsimp only
  let H:=fun n v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α/Real.log (nreal n)
  have h0:0<α:=by linarith
  have h1:α≠1:=ne_of_gt hα
  have hpos (n:ℕ) (v:ℝ):0≤H n v:=div_nonneg (pureRenyi_nonneg _ _ _ _ _ α (ha n) (hb n) h0 h1) (logDepth_pos n).le
  have hup:∀ᶠ n in atTop,∀ v,H n v≤d+C/Real.log (nreal n):=by
    filter_upwards [hupper] with n hn
    intro v
    dsimp [H]
    apply (div_le_iff₀ (logDepth_pos n)).2
    calc
      _ ≤ _ :=pureRenyi_upper _ _ _ _ _ α (ha n) (hb n) h0 h1
      _ ≤ _ :=hn.trans_eq (by field_simp [(logDepth_pos n).ne'])
  have hP:TendstoInMeasure ν H atTop (fun _=>0):=by
    apply tendstoInMeasure_iff_measureReal_norm.2
    intro ε hε
    apply Metric.tendsto_atTop.2
    intro γ hγ
    obtain ⟨B,hB⟩:∃ B:ℕ, ν.real {v : ℝ | (B:ℝ)< |v|}<γ:=
      ((real_clock_tail ν).eventually (eventually_lt_nhds hγ)).exists
    let K:=α/(α-1)*(-Real.log (w0^2*(1-4*(1/8:ℝ))))
    have hK:∀ᶠ n in atTop,K/Real.log (nreal n)<ε:=
      (logDepth_div_const K).eventually (eventually_lt_nhds hε)
    apply eventually_atTop.1
    filter_upwards [hw,hslow B,hK] with n hnw hns hnK
    have hbad:ν.real {v|ε≤‖H n v - 0‖}≤ν.real {v : ℝ | (B:ℝ)< |v|}:=by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro v hv
      by_contra hnot
      have hvB:|v|≤B:=not_lt.mp hnot
      have hslow' := pureRenyi_slow_rectangle (E n) (F n) (a n) (b n) (T n*v) α (1/8)
        (f n) (g n) (ha n) (hf n) (hg n) hα i j (by norm_num) (hns v hvB) (hb n)
      have hlog:Real.log (w0^2*(1-4*(1/8:ℝ))) ≤
            Real.log ((partMass (a n) (f n) i*partMass (b n) (g n) j)^2*(1-4*(1/8:ℝ))):=
        Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0.le hnw _) (by norm_num))
      have hlast:pureRenyi (E n) (F n) (a n) (b n) (T n*v) α≤K:=
        hslow'.trans (mul_le_mul_of_nonneg_left (neg_le_neg hlog) (div_nonneg h0.le (by linarith)))
      have hlt:(H n v)<ε:=(div_le_div_of_nonneg_right hlast (logDepth_pos n).le).trans_lt hnK
      change ε≤‖H n v-0‖ at hv
      simp [Real.norm_eq_abs,abs_of_nonneg (hpos n v)] at hv
      exact (not_lt_of_ge hv) hlt
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤ν.real {x|ε≤‖H n x-0‖} from ENNReal.toReal_nonneg)]
    exact hbad.trans_lt hB
  refine ⟨hP,?_⟩
  apply bounded_probability_expectation ν H 0 (d+1) (fun n=>(hm n).div_const _)
  · filter_upwards [hup,(logDepth_div_const C).eventually (eventually_lt_nhds zero_lt_one)] with n hn hC'
    intro v
    simpa [abs_of_nonneg (hpos n v)] using (show H n v≤d+1 by linarith [hn v])
  · exact hP
#print axioms real_clock_tail
#print axioms high_renyi_probability_expectation
end FractalFiniteInfoEntropy
