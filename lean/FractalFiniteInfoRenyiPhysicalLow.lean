import FractalFiniteInfoRenyiPurityIntegrable
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace FractalFiniteInfoEntropy
open FractalPairEntropy FractalPurity FractalOverlap FractalFiniteInfo FractalEntropyFinite
variable {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,DecidableEq (S n)] [∀ n,Nonempty (S n)]
    [∀ n,Fintype (R n)] [∀ n,DecidableEq (R n)] [∀ n,Nonempty (R n)]

/-- Actual low-order pure Rényi logarithmic law under quantitative
Fourier decay of the timing density. The fast rectangle is selected from
the two Gaussian CLTs and its polynomial purity estimate follows from
the spectral collision bounds and relative product-energy gaps. -/
theorem low_renyi_log_physical (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:(n:ℕ)→S n→ℝ) (F:(n:ℕ)→R n→ℝ)
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ)
    (X:(n:ℕ)→S n→ℝ) (Y:(n:ℕ)→R n→ℝ) (T scale cA cB:ℕ→ℝ)
    (α d C z σA σB CFourier:ℝ) (hα:0<α) (hlt:α<1) (hd:0≤d) (hC:0≤C)
    (hσA:0<σA) (hσB:0<σB) (hT:∀ n,0<T n) (hscale:∀ᶠ n in atTop,0≤scale n)
    (hcA:∀ n,0<cA n) (hcB:∀ n,0<cB n) (hCF:0≤CFourier)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (hE:∀ n,Function.Injective (E n)) (hF:∀ n,Function.Injective (F n))
    (hX:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 (scaledProb stdGauss σA)))
    (hY:Tendsto (fun n=>specProb (fun j=>Complex.normSq (b n j)) (Y n) (fun _=>Complex.normSq_nonneg _) (hb n)) atTop (𝓝 (scaledProb stdGauss σB)))
    (hlog:∀ n i j,T n* |E n i| * |F n j|=Real.exp (scale n*(X n i+Y n j+z)))
    (hgapA:∀ n i j,E n i≠E n j → cA n*max |E n i| |E n j|≤ |E n i-E n j|)
    (hgapB:∀ n i j,F n i≠F n j → cB n*max |F n i| |F n j|≤ |F n i-F n j|)
    (hFourier:∀ u,u≠0 → ‖timingChar ν u‖≤CFourier/ |u|)
    (hcollA:∀ᶠ n in atTop,∑ i,Complex.normSq (a n i)^2≤C*Real.exp (-d*Real.log (nreal n)))
    (hcollB:∀ᶠ n in atTop,∑ i,Complex.normSq (b n i)^2≤C*Real.exp (-d*Real.log (nreal n)))
    (herror:∀ᶠ n in atTop,CFourier/(cA n*cB n*Real.exp (scale n*2))≤Real.exp (-d*Real.log (nreal n)))
    (hupper:∀ᶠ n in atTop,renyi (fun k=>Complex.normSq (a n k)) α≤d*Real.log (nreal n)+C):
    let H:=fun n v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α/Real.log (nreal n)
    TendstoInMeasure ν H atTop (fun _=>d) ∧ Tendsto (fun n=>∫ v,H n v ∂ν) atTop (𝓝 d):=by
  dsimp only
  let H:=fun n v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α/Real.log (nreal n)
  let l:ℝ:= -z/2+1
  let f:=fun n=>tailBin l ∘ X n
  let g:=fun n=>tailBin l ∘ Y n
  obtain ⟨mA,hmA,hf⟩:=tailBin_uniform_pos a X ha σA l hσA hX
  obtain ⟨mB,hmB,hg⟩:=tailBin_uniform_pos b Y hb σB l hσB hY
  let w0:=mA*mB
  have hw0:0<w0:=mul_pos hmA hmB
  let P:=fun n v=>(purity (E n) (F n) (partAmp (a n) (f n) 1) (partAmp (b n) (g n) 1) (T n*v)).re
  let C0:=C/mA^2+C/mB^2+1
  have hC0:0≤C0:=by dsimp [C0]; positivity
  have hmean:∀ᶠ n in atTop,∫ v,P n v ∂ν≤C0*Real.exp (-d*Real.log (nreal n)):=by
    filter_upwards [hf,hg,hscale,hcollA,hcollB,herror] with n hnf hng hsc hc1 hc2 herr
    have hfp:∀ i,0<partMass (a n) (f n) i:=fun i=>hmA.trans_le (hnf i)
    have hgp:∀ j,0<partMass (b n) (g n) j:=fun j=>hmB.trans_le (hng j)
    have hfast (x:S n) (y:R n) (hx:f n x=1) (hy:g n y=1):2≤X n x+Y n y+z:=by
      have hx':l≤X n x:=by by_contra! h; simp [f,tailBin,Function.comp_def,h] at hx
      have hy':l≤Y n y:=by by_contra! h; simp [g,tailBin,Function.comp_def,h] at hy
      dsimp [l] at hx' hy'
      linarith
    have hh:=fast_rectangle_mean_purity ν (E n) (F n) (X n) (Y n) (a n) (b n)
      (f n) (g n) 1 1 (hfp 1) (hgp 1) (T n) (scale n) z (cA n) (cB n) CFourier 2
      (hT n) hsc (hcA n) (hcB n) hCF (hE n) (hF n) (hlog n) (hgapA n) (hgapB n) hfast hFourier
    have h1:(∑ x,Complex.normSq (a n x)^2)/(partMass (a n) (f n) 1)^2 ≤ C/mA^2*Real.exp (-d*Real.log (nreal n)):=by
      calc
        _≤(C*Real.exp (-d*Real.log (nreal n)))/(partMass (a n) (f n) 1)^2:=div_le_div_of_nonneg_right hc1 (by positivity)
        _≤_:=by
          rw [mul_comm C, mul_div_assoc, mul_comm]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hmA.le (hnf 1) _)) (Real.exp_nonneg _)
    have h2:(∑ x,Complex.normSq (b n x)^2)/(partMass (b n) (g n) 1)^2 ≤ C/mB^2*Real.exp (-d*Real.log (nreal n)):=by
      calc
        _≤(C*Real.exp (-d*Real.log (nreal n)))/(partMass (b n) (g n) 1)^2:=div_le_div_of_nonneg_right hc2 (by positivity)
        _≤_:=by
          rw [mul_comm C,mul_div_assoc,mul_comm]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hmB.le (hng 1) _)) (Real.exp_nonneg _)
    unfold P
    rw [←observedPurity_re]
    unfold C0
    linarith [hh,h1,h2,herr]
  have hfast:∀ ε>0,Tendsto (fun n=>ν.real {v|Real.exp (-(d-ε)*Real.log (nreal n))≤P n v}) atTop (𝓝 0):=by
    intro ε hε
    apply bad_purity_prob ν P d C0 ε hε hC0
    · intro n
      exact (purity_integrable ν _ _ _ _ _).re
    · exact fun n v=>purity_re_nonneg _ _ _ _ _
    · exact hmean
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
        ν.real {v|Real.exp (-(d-ε/4)*Real.log (nreal n))≤P n v}:=by
      filter_upwards [hup,hf,hg,hl.eventually (eventually_gt_nhds (show -(ε/4)<0 by linarith)),
        hu.eventually (eventually_lt_nhds hε4)] with n hnu hnf hng hnL hnU
      have hfp:∀ i,0<partMass (a n) (f n) i:=fun i=>hmA.trans_le (hnf i)
      have hgp:∀ j,0<partMass (b n) (g n) j:=fun j=>hmB.trans_le (hng j)
      have hnw:w0≤partMass (a n) (f n) 1*partMass (b n) (g n) 1:=
        mul_le_mul (hnf 1) (hng 1) hmB.le (hfp 1).le
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro v hv
      by_contra hnot
      have hPpos:0<P n v:=by
        unfold P
        rw [←pureMoment_two]
        exact pureMoment_pos _ _ _ _ _ _ (partAmp_norm _ _ _ (hfp 1)) (partAmp_norm _ _ _ (hgp 1))
      have hnot' : P n v < Real.exp (-(d-ε/4)*Real.log (nreal n)):=not_le.mp hnot
      have hll:=Real.log_lt_log hPpos hnot'
      rw [Real.log_exp] at hll
      have hlog':=Real.log_le_log hw0 hnw
      have hlow:=pureRenyi_fast_rectangle (E n) (F n) (a n) (b n) (T n*v) α (f n) (g n) (ha n) (hb n) hfp hgp hα hlt 1 1
      have hlt':d-ε/2<H n v:=by
        apply (lt_div_iff₀ (logDepth_pos n)).2
        rw [lt_div_iff₀ (logDepth_pos n)] at hnL
        have hnL': -(ε/4)*Real.log (nreal n) <
            Real.log (partMass (a n) (f n) 1*partMass (b n) (g n) 1)/(1-α):=
          hnL.trans_le (div_le_div_of_nonneg_right hlog' (sub_nonneg.mpr hlt.le))
        change -Real.log (P n v)+Real.log (partMass (a n) (f n) 1*partMass (b n) (g n) 1)/(1-α) ≤ _ at hlow
        change (d-ε/2)*Real.log (nreal n)<pureRenyi (E n) (F n) (a n) (b n) (T n*v) α
        nlinarith
      have hhi':H n v<d+ε/4:=(hnu v).trans_lt (by linarith)
      change ε≤‖H n v-d‖ at hv
      rw [Real.norm_eq_abs] at hv
      exact not_lt_of_ge hv (abs_lt.2 ⟨by linarith,by linarith⟩)
    exact squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) hbound (hfast (ε/4) hε4)
  refine ⟨hP,?_⟩
  apply bounded_probability_expectation ν H d (d+1)
    (fun n=>((pureRenyi_continuous (E n) (F n) (a n) (b n) α hα (ha n) (hb n)).comp
      (continuous_const.mul continuous_id)).measurable.div_const _)
  · filter_upwards [hup,(logDepth_div_const C).eventually (eventually_lt_nhds zero_lt_one)] with n hn hC'
    intro v
    exact abs_le.2 ⟨by linarith [hpos n v],by linarith [hn v]⟩
  · exact hP
#print axioms low_renyi_log_physical
end FractalFiniteInfoEntropy
