import FractalFiniteInfoRenyiPhysicalFastTail
import FractalFiniteInfoRenyiBinCLT
import FractalFiniteInfoRenyiConditional
import FractalFiniteInfoRenyiShannonEventual
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace FractalFiniteInfoEntropy
open FractalPairEntropy FractalPurity FractalOverlap FractalFiniteInfo FractalEntropyFinite
variable {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,DecidableEq (S n)] [∀ n,Nonempty (S n)]
    [∀ n,Fintype (R n)] [∀ n,DecidableEq (R n)] [∀ n,Nonempty (R n)]

theorem shannon_log_physical (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:(n:ℕ)→S n→ℝ) (F:(n:ℕ)→R n→ℝ)
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ)
    (X:(n:ℕ)→S n→ℝ) (Y:(n:ℕ)→R n→ℝ) (T scale cA cB:ℕ→ℝ)
    (d C z σA σB CFourier D cardC:ℝ) (hd:0≤d) (hC:0≤C)
    (hσA:0<σA) (hσB:0<σB) (hT:∀ n,0<T n) (hscale:Tendsto scale atTop atTop)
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
    (herror:∀ m>0,∀ᶠ n in atTop,CFourier/(cA n*cB n*Real.exp (scale n*m))≤Real.exp (-d*Real.log (nreal n)))
    (hupper:∀ᶠ n in atTop,renyi (fun k=>Complex.normSq (a n k)) (1/2)≤d*Real.log (nreal n)+C)
    (hcard:∀ᶠ n in atTop,Real.log (Fintype.card (S n):ℝ)≤D*Real.log (nreal n)+cardC):
    let p:=((sumLaw (scaledProb stdGauss σA) (scaledProb stdGauss σB):Measure ℝ).real (Ioi (-z)))
    let H:=fun n v=>pureEntropy (E n) (F n) (a n) (b n) (T n*v)/Real.log (nreal n)
    TendstoInMeasure ν H atTop (fun _=>d*p) ∧ Tendsto (fun n=>∫ v,H n v ∂ν) atTop (𝓝 (d*p)):=by
  dsimp only
  let p:=((sumLaw (scaledProb stdGauss σA) (scaledProb stdGauss σB):Measure ℝ).real (Ioi (-z)))
  have hp:0≤p:=ENNReal.toReal_nonneg
  have hp1:p≤1:=by
    unfold p
    rw [←ENNReal.toReal_one]
    exact ENNReal.toReal_mono (by simp) (by exact prob_le_one)
  apply shannon_probability_expectation_eventual ν E F a b T d p C hd hp hp1 hC ha hb
  · filter_upwards [hupper] with n h
    exact (entropy_le_low_renyi _ (fun _=>Complex.normSq_nonneg _) (ha n) (1/2) (by norm_num) (by norm_num)).trans h
  · intro n
    exact ((pureEntropy_continuous (E n) (F n) (a n) (b n) (ha n) (hb n)).comp (continuous_const.mul continuous_id)).measurable
  · intro δ hδ
    obtain ⟨l,w,m,mA,mB,k,hw,hm,hmA,hmB,hf,hg,hMass⟩:=rectangular_bin_CLT a b X Y ha hb σA σB z δ hσA hσB hδ hX hY
    let f:=fun n=>logBin l w k hw ∘ X n
    let g:=fun n=>logBin l w k hw ∘ Y n
    let Fast:=rectangleFast l w z m (k:=k)
    let Slow:=rectangleSlow l w z m (k:=k)
    let A:=fun (x:Fin (k+2)×Fin (k+2)) n v=>pureEntropy (E n) (F n)
      (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)
    have hfpos:∀ᶠ n in atTop,∀ i,0<partMass (a n) (f n) i:=hf.mono fun _ h i=>hmA.trans_le (h i)
    have hgpos:∀ᶠ n in atTop,∀ j,0<partMass (b n) (g n) j:=hg.mono fun _ h j=>hmB.trans_le (h j)
    refine ⟨k+1,k+1,f,g,Fast,Slow,hfpos,hgpos,hMass,?_⟩
    have hscale0:∀ᶠ n in atTop,0≤scale n:=hscale.eventually (eventually_ge_atTop 0)
    have hAll:∀ᶠ n in atTop,∀ x v,A x n v≤(d+δ)*Real.log (nreal n):=by
      filter_upwards [hf,hg,hupper,(logDepth_div_const (C-Real.log mA)).eventually (eventually_lt_nhds hδ)] with n hnA hnB hU hCδ
      intro x v
      have hA:=hmA.trans_le (hnA x.2)
      have hB:=hmB.trans_le (hnB x.1)
      have hD: C-Real.log mA<δ*Real.log (nreal n):=(div_lt_iff₀ (logDepth_pos n)).1 hCδ
      have hL:=Real.log_le_log hmA (hnA x.2)
      calc
        A x n v≤entropy (fun j=>Complex.normSq (partAmp (a n) (f n) x.2 j)):=
          (actual_entropy_bounds _ _ _ _ _ (partAmp_norm _ _ _ hA) (partAmp_norm _ _ _ hB)).2
        _≤renyi (fun j=>Complex.normSq (a n j)) (1/2)-Real.log (partMass (a n) (f n) x.2):=
          conditional_shannon_upper _ _ _ (ha n) hA
        _≤_:=by linarith
    let BF:=fun x n=>{v:ℝ|Fast x ∧ A x n v<(d-δ)*Real.log (nreal n)}
    have hFast (x:Fin (k+2)×Fin (k+2)):Tendsto (fun n=>ν.real (BF x n)) atTop (𝓝 0):=by
      by_cases hx:Fast x
      · have hphysical:∀ᶠ n in atTop,∀ (u:S n) (v:R n), f n u=x.2 → g n v=x.1 → m≤X n u+Y n v+z:=by
          exact Eventually.of_forall fun n u v hu hv=>rectangleFast_physical l w z m k hw _ _ (by
            change logBin l w k hw (X n u)=x.2 at hu
            change logBin l w k hw (Y n v)=x.1 at hv
            rw [hu,hv]
            exact hx)
        have hh:=fast_purity_tail_physical ν E F a b X Y T scale cA cB f g x.2 x.1 d C z m mA mB CFourier hC hmA hmB hT hscale0 hcA hcB hCF hf hg hE hF hlog hgapA hgapB hFourier hcollA hcollB (herror m hm) hphysical δ hδ
        apply squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) _ hh
        filter_upwards [hfpos,hgpos] with n hna hnb
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        apply measure_mono
        intro v hv
        have ha' :=partAmp_norm (a n) (f n) x.2 (hna x.2)
        have hb' :=partAmp_norm (b n) (g n) x.1 (hnb x.1)
        have hL: -Real.log (purity (E n) (F n) (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)).re≤A x n v :=
          (actual_entropy_bounds _ _ _ _ _ ha' hb').1
        have hP:0<(purity (E n) (F n) (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)).re:=by
          rw [←pureMoment_two]
          exact pureMoment_pos _ _ _ _ _ _ ha' hb'
        have hh': -(d-δ)*Real.log (nreal n)≤Real.log (purity (E n) (F n) (partAmp (a n) (f n) x.2) (partAmp (b n) (g n) x.1) (T n*v)).re:=by
          have hV:=hv.2
          linarith
        have ht:=Real.exp_le_exp.mpr hh'
        rwa [Real.exp_log hP] at ht
      · have he:∀ n,BF x n=∅:=by intro n; ext v; simp [BF,hx]
        simp [he]
    let Bfast:=fun n=>⋃ x,BF x n
    have hBF:Tendsto (fun n=>ν.real (Bfast n)) atTop (𝓝 0):=by
      have hh:=tendsto_finsetSum (univ:Finset (Fin (k+2)×Fin (k+2))) (fun x _=>hFast x)
      simp only [sum_const_zero] at hh
      apply squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) _ hh
      exact Eventually.of_forall fun n=>measureReal_iUnion_fintype_le (μ:=ν) (fun x=>BF x n)
    let Bslow:=fun n=>{v:ℝ|∃ x,Slow x ∧ δ*Real.log (nreal n)<A x n v}
    have hSlow (B:ℕ):∀ᶠ n in atTop,∀ x v,Slow x → |v|≤(B:ℝ) → A x n v≤δ*Real.log (nreal n):=by
      have hDecay:Tendsto (fun n=>Real.exp (-(scale n*m))) atTop (𝓝 0):=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hscale.atTop_mul_const hm))
      have hRate:Tendsto (fun n=>2/Real.log (nreal n)+4*(B:ℝ)*Real.exp (-(scale n*m))*(D+cardC/Real.log (nreal n))) atTop (𝓝 0):=by
        have hh: Tendsto (fun n=>D+cardC/Real.log (nreal n)) atTop (𝓝 (D+0)):=tendsto_const_nhds.add (logDepth_div_const cardC)
        convert (logDepth_div_const 2).add (((tendsto_const_nhds (x:=4*(B:ℝ))).mul hDecay).mul hh) using 1 <;> simp
      filter_upwards [hfpos,hgpos,hscale0,hcard,hRate.eventually (eventually_lt_nhds hδ)] with n hnA hnB hsc hncard hR
      intro x v hx hv
      have hsmall (u:S n) (j:R n)
          (hu:partAmp (a n) (f n) x.2 u≠0) (hj:partAmp (b n) (g n) x.1 j≠0):
          |E n u*F n j*(T n*v)|≤(B:ℝ)*Real.exp (-(scale n*m)):=by
        have hu':=partAmp_visible _ _ _ _ hu
        have hj':=partAmp_visible _ _ _ _ hj
        have hs:=rectangleSlow_physical l w z m k hw (X n u) (Y n j) (by
          change logBin l w k hw (X n u)=x.2 at hu'
          change logBin l w k hw (Y n j)=x.1 at hj'
          rwa [hu',hj'])
        have he:Real.exp (scale n*(X n u+Y n j+z))≤Real.exp (-(scale n*m)):=by
          apply Real.exp_le_exp.mpr
          simpa only [mul_neg] using mul_le_mul_of_nonneg_left hs hsc
        have heq:|E n u*F n j*(T n*v)|=Real.exp (scale n*(X n u+Y n j+z))*|v|:=by
          rw [←hlog n u j,abs_mul,abs_mul,abs_mul,abs_of_pos (hT n)]
          ring
        rw [heq,mul_comm]
        exact mul_le_mul hv he (Real.exp_nonneg _) (by positivity)
      have h0:=pureEntropy_slow (E n) (F n) _ _ (T n*v) ((B:ℝ)*Real.exp (-(scale n*m)))
        (partAmp_norm _ _ _ (hnA x.2)) (partAmp_norm _ _ _ (hnB x.1)) hsmall
      have hbound:=mul_le_mul_of_nonneg_left hncard (show 0≤4*((B:ℝ)*Real.exp (-(scale n*m))) by positivity)
      have hR': (2/Real.log (nreal n)+4*(B:ℝ)*Real.exp (-(scale n*m))*(D+cardC/Real.log (nreal n)))*Real.log (nreal n)<δ*Real.log (nreal n):=mul_lt_mul_of_pos_right hR (logDepth_pos n)
      have hEq: (2/Real.log (nreal n)+4*(B:ℝ)*Real.exp (-(scale n*m))*(D+cardC/Real.log (nreal n)))*Real.log (nreal n)=2+4*((B:ℝ)*Real.exp (-(scale n*m)))*(D*Real.log (nreal n)+cardC):=by
        field_simp [(logDepth_pos n).ne']
        <;> ring
      rw [hEq] at hR'
      exact h0.trans (by linarith)
    have hBS:Tendsto (fun n=>ν.real (Bslow n)) atTop (𝓝 0):=by
      apply Metric.tendsto_atTop.2
      intro ε hε
      obtain ⟨B,hB⟩:=((real_clock_tail ν).eventually (eventually_lt_nhds hε)).exists
      obtain ⟨N,hN⟩:=eventually_atTop.1 (hSlow B)
      refine ⟨N,fun n hn=>?_⟩
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (measureReal_nonneg)]
      apply lt_of_le_of_lt _ hB
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro v hv
      obtain ⟨x,hx,hbad⟩:=hv
      exact lt_of_not_ge fun h=>not_lt_of_ge (hN n hn x v hx h) hbad
    apply squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) _ (by simpa only [add_zero] using hBF.add hBS)
    filter_upwards [hAll] with n hna
    calc
      _≤ν.real (Bfast n∪Bslow n):=by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        apply measure_mono
        intro v hv
        by_contra hnot
        have hn:=not_or.mp (show ¬(v∈Bfast n∨v∈Bslow n) from hnot)
        apply hv
        refine ⟨?_,?_,fun x=>hna x v⟩
        · intro x hx
          exact le_of_not_gt fun hh=>hn.1 (mem_iUnion.2 ⟨x,hx,hh⟩)
        · intro x hx
          exact le_of_not_gt fun hh=>hn.2 ⟨x,hx,hh⟩
      _≤_:=measureReal_union_le _ _
#print axioms shannon_log_physical
end FractalFiniteInfoEntropy
