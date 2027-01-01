import FractalFiniteInfoRenyiPhysicalBins
import FractalFiniteInfoRenyiMeasurable
import FractalFiniteInfoRenyiHighSpectral
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace FractalFiniteInfoEntropy
open FractalPairEntropy FractalPurity FractalOverlap FractalFiniteInfo FractalEntropyFinite
variable {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,DecidableEq (S n)] [∀ n,Nonempty (S n)]
    [∀ n,Fintype (R n)] [∀ n,DecidableEq (R n)] [∀ n,Nonempty (R n)]

/-- Actual high-order pure Rényi branch on the log-time window. The
coherent rectangle and its positive mass are constructed from the two
nondegenerate Gaussian CLTs. No entropy measurability or timing-tail
hypotheses are assumed. -/
theorem high_renyi_log_physical (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:(n:ℕ)→S n→ℝ) (F:(n:ℕ)→R n→ℝ)
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ)
    (X:(n:ℕ)→S n→ℝ) (Y:(n:ℕ)→R n→ℝ) (T scale:ℕ→ℝ)
    (α d C z cA cB:ℝ) (hα:1<α) (hd:0≤d) (hC:0≤C)
    (hcA:0<cA) (hcB:0<cB) (hT:∀ n,0<T n) (hscale:Tendsto scale atTop atTop)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (hX:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 (scaledProb stdGauss cA)))
    (hY:Tendsto (fun n=>specProb (fun j=>Complex.normSq (b n j)) (Y n) (fun _=>Complex.normSq_nonneg _) (hb n)) atTop (𝓝 (scaledProb stdGauss cB)))
    (hlog:∀ n i j,T n* |E n i| * |F n j|=Real.exp (scale n*(X n i+Y n j+z)))
    (hupper:∀ᶠ n in atTop,entropy (fun k=>Complex.normSq (a n k))≤d*Real.log (nreal n)+C):
    let H:=fun n v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α/Real.log (nreal n)
    TendstoInMeasure ν H atTop (fun _=>0) ∧ Tendsto (fun n=>∫ v,H n v ∂ν) atTop (𝓝 0):=by
  dsimp only
  let H:=fun n v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α/Real.log (nreal n)
  let l:ℝ:= -z/2-1
  let f:=fun n=>tailBin l ∘ X n
  let g:=fun n=>tailBin l ∘ Y n
  obtain ⟨mA,hmA,hf⟩:=tailBin_uniform_pos a X ha cA l hcA hX
  obtain ⟨mB,hmB,hg⟩:=tailBin_uniform_pos b Y hb cB l hcB hY
  let w0:=mA*mB
  have hw0:0<w0:=mul_pos hmA hmB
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
      _ ≤ _ :=(high_renyi_le_entropy _ (fun _=>Complex.normSq_nonneg _) (ha n) α hα).trans hn
      _ = _ :=by field_simp [(logDepth_pos n).ne']
  have hslow (B:ℕ):∀ᶠ n in atTop,∀ v:ℝ,|v|≤B→∀ x y,f n x=0 → g n y=0 →
      |E n x*F n y*(T n*v)|≤1/8:=by
    have hexp:Tendsto (fun n=>Real.exp (-(scale n*2))) atTop (𝓝 0):=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hscale.atTop_mul_const (by norm_num))
    have he:Tendsto (fun n=>(B:ℝ)*Real.exp (-(scale n*2))) atTop (𝓝 0):=by simpa using hexp.const_mul (B:ℝ)
    filter_upwards [hscale.eventually (eventually_ge_atTop 0),he.eventually (eventually_lt_nhds (by norm_num: (0:ℝ)<1/8))] with n hs hB
    intro v hv x y hx hy
    have hx':X n x<l:=by by_contra h; simp [f,tailBin,Function.comp_def,h] at hx
    have hy':Y n y<l:=by by_contra h; simp [g,tailBin,Function.comp_def,h] at hy
    have hxy:X n x+Y n y+z≤ -2:=by dsimp [l] at hx' hy'; linarith
    have hf:T n* |E n x| * |F n y|≤Real.exp (-(scale n*2)):=by
      rw [hlog]
      exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hxy hs])
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (hT n)]
    calc
      _ = |v| *(T n* |E n x| * |F n y|):=by ring
      _ ≤ _ :=mul_le_mul hv hf (mul_nonneg (mul_nonneg (hT n).le (abs_nonneg _)) (abs_nonneg _)) (Nat.cast_nonneg B)
      _ ≤ _ :=hB.le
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
    filter_upwards [hf,hg,hslow B,hK] with n hnf hng hns hnK
    have hbad:ν.real {v|ε≤‖H n v - 0‖}≤ν.real {v : ℝ | (B:ℝ)< |v|}:=by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro v hv
      by_contra hnot
      have hvB:|v|≤B:=not_lt.mp hnot
      have hfp : ∀ i,0<partMass (a n) (f n) i:=fun i=>hmA.trans_le (hnf i)
      have hgp : ∀ j,0<partMass (b n) (g n) j:=fun j=>hmB.trans_le (hng j)
      have hnw:w0≤partMass (a n) (f n) 0*partMass (b n) (g n) 0:=
        mul_le_mul (hnf 0) (hng 0) hmB.le (hfp 0).le
      have hslow' := pureRenyi_slow_rectangle (E n) (F n) (a n) (b n) (T n*v) α (1/8)
        (f n) (g n) (ha n) hfp hgp hα 0 0 (by norm_num) (hns v hvB) (hb n)
      have hlog':Real.log (w0^2*(1-4*(1/8:ℝ))) ≤
            Real.log ((partMass (a n) (f n) 0*partMass (b n) (g n) 0)^2*(1-4*(1/8:ℝ))):=
        Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0.le hnw _) (by norm_num))
      have hlast:pureRenyi (E n) (F n) (a n) (b n) (T n*v) α≤K:=
        hslow'.trans (mul_le_mul_of_nonneg_left (neg_le_neg hlog') (div_nonneg h0.le (by linarith)))
      have hlt:(H n v)<ε:=(div_le_div_of_nonneg_right hlast (logDepth_pos n).le).trans_lt hnK
      change ε≤‖H n v-0‖ at hv
      simp [Real.norm_eq_abs,abs_of_nonneg (hpos n v)] at hv
      exact (not_lt_of_ge hv) hlt
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤ν.real {x|ε≤‖H n x-0‖} from ENNReal.toReal_nonneg)]
    exact hbad.trans_lt hB
  refine ⟨hP,?_⟩
  apply bounded_probability_expectation ν H 0 (d+1)
    (fun n=>((pureRenyi_continuous (E n) (F n) (a n) (b n) α h0 (ha n) (hb n)).comp
      (continuous_const.mul continuous_id)).measurable.div_const _)
  · filter_upwards [hup,(logDepth_div_const C).eventually (eventually_lt_nhds zero_lt_one)] with n hn hC'
    intro v
    simpa [abs_of_nonneg (hpos n v)] using (show H n v≤d+1 by linarith [hn v])
  · exact hP
#print axioms high_renyi_log_physical
end FractalFiniteInfoEntropy
