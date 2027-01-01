import FractalFiniteInfoEntropyCriticalLimit

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalDensityMarginals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Critical mixed marginal entropy asymptotic from actual independent
finite spectral CLTs. All central bins, shell control, tail removal,
normalized mixtures and spectral entropy inequalities are proved
inside the endpoint. The remaining hypotheses are explicit arithmetic
gap/clock error bounds and collision/entropy growth of the spectrum. -/
theorem critical_left_entropy_limit {I J:ℕ→Type*}
    [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)] [∀ n,Nonempty (I n)]
    [∀ n,Fintype (J n)] [∀ n,DecidableEq (J n)] [∀ n,Nonempty (J n)]
    (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:(n:ℕ)→I n→ℝ) (F:(n:ℕ)→J n→ℝ)
    (a:(n:ℕ)→I n→ℂ) (b:(n:ℕ)→J n→ℂ)
    (X:(n:ℕ)→I n→ℝ) (Y:(n:ℕ)→J n→ℝ)
    (T scale c:ℕ→ℝ) (α β s C d C0 D:ℝ)
    (hα:0<α) (hβ:0<β) (hC:0≤C) (hd:0≤d) (hC0:0≤C0) (hD:0≤D)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (hT:∀ n,0<T n) (hscale:∀ᶠ n in atTop,0<scale n) (hc:∀ n,0<c n)
    (hE:∀ n,Function.Injective (E n))
    (hcol:∀ᶠ n in atTop,∑ i,Complex.normSq (a n i)^2≤Real.exp (C0-d*Real.log n))
    (hH:∀ᶠ n in atTop,entropy (fun i=>Complex.normSq (a n i))≤d*Real.log n+C0)
    (hcard:∀ᶠ n in atTop,Real.log (Fintype.card (I n):ℝ)/Real.log n≤D)
    (hlog:∀ᶠ n in atTop,∀ i j,T n* |E n i| * |F n j|=Real.exp (scale n*(X n i+Y n j+s)))
    (hgap:∀ n i j,i≠j → c n*max |E n i| |E n j|≤|E n i-E n j|)
    (hsmall:∀ u,‖timingChar ν u-1‖≤C* |u|)
    (hlarge:∀ u,u≠0 → ‖timingChar ν u‖≤C/|u|)
    (herror:∀ m:ℝ,0<m → Tendsto (fun n=>entropyError (Fintype.card (I n)) (logKernelError C (c n) (scale n) m)/Real.log n) atTop (𝓝 0))
    (hX:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 (scaledProb stdGauss α)))
    (hY:Tendsto (fun n=>specProb (fun j=>Complex.normSq (b n j)) (Y n) (fun _=>Complex.normSq_nonneg _) (hb n)) atTop (𝓝 (scaledProb stdGauss β))) :
    Tendsto (fun n=>spectralEntropy (leftReduction (timedJoint ν (E n) (F n) (a n) (b n) (T n)))
      (timedLeft_psd ν (E n) (F n) (a n) (b n) (T n)).isHermitian/Real.log n) atTop
      (𝓝 (d*((sumLaw (scaledProb stdGauss α) (scaledProb stdGauss β):Measure ℝ).real (Ioi (-s))))) := by
  let p:=fun n=>pairProb (a n) (b n) (fun i j=>0<X n i+Y n j+s)
  let H:=fun n=>spectralEntropy (leftReduction (timedJoint ν (E n) (F n) (a n) (b n) (T n)))
      (timedLeft_psd ν (E n) (F n) (a n) (b n) (T n)).isHermitian
  have hp:=pairProb_fast_CLT a b X Y ha hb α β s hβ hX hY
  change Tendsto p atTop _ at hp
  have hdiff : Tendsto (fun n=>H n/Real.log n-d*p n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htol:0<ε/(4*(D+d+1)):=div_pos hε (by positivity)
    obtain ⟨l,w,m,k,hw,hm,hq⟩:=bin_tolerance_exists α β s (ε/(4*(D+d+1))) hβ htol
    have hYocc := (bins_eventually_positive b Y hb β hβ hY l w s m k hw hm).1
    have hXocc := (bins_eventually_positive a X ha α hα hX l w s m k hw hm).2
    let q:=fun n=>(∑ j,if Y n j<l∨l+k*w≤Y n j then Complex.normSq (b n j) else 0)+
      (∑ i,∑ j,if |X n i+Y n j+s|<m+w then Complex.normSq (a n i)*Complex.normSq (b n j) else 0)
    have hqCLT:=logBin_error_CLT a b X Y ha hb α β s l w m hβ hw hm k hX hY
    have hqsmall : ∀ᶠ n in atTop,q n<ε/(4*(D+d+1)) := hqCLT.eventually (gt_mem_nhds hq)
    have hconst : Tendsto (fun n:ℕ=>(Real.log (k+2:ℝ)+Real.log 3+2*C0+2)/Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have ht:=hconst.add (herror m hm)
    rw [add_zero] at ht
    have herrors:= ht.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
    filter_upwards [hYocc,hXocc,hscale,hcol,hH,hcard,hlog,hqsmall,herrors,eventually_gt_atTop 1] with n
      hnY hnX hns hnc hnH hnd hnl hnq hne hn
    have hlogn:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast hn)
    have hfin:=logBins_left_residual ν (E n) (F n) (a n) (b n) (X n) (Y n)
      (T n) (scale n) s m l w (c n) C (d*Real.log n) C0 k hw (hT n) hns hm (hc n) hC
      (mul_nonneg hd hlogn.le) hC0 (ha n) (hb n) (hE n) hnc hnH hnl
      (hgap n) hsmall hlarge hnY hnX
    dsimp only at hfin
    change |H n-p n*(d*Real.log n)|≤Real.log (k+2:ℝ)+Real.log 3+
      q n*(Real.log (Fintype.card (I n):ℝ)+d*Real.log n)+
      entropyError (Fintype.card (I n)) (logKernelError C (c n) (scale n) m)+2*C0+2 at hfin
    have hdiv:=div_le_div_of_nonneg_right hfin hlogn.le
    rw [Real.dist_eq,sub_zero]
    have heq : H n/Real.log n-d*p n=(H n-p n*(d*Real.log n))/Real.log n := by field_simp
    rw [heq,abs_div,abs_of_nonneg hlogn.le]
    apply lt_of_le_of_lt hdiv
    have hqnon:0≤q n:=add_nonneg
      (sum_nonneg fun j _=>ite_nonneg (Complex.normSq_nonneg _) le_rfl)
      (sum_nonneg fun i _=>sum_nonneg fun j _=>ite_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) le_rfl)
    have hqbound : q n*(D+d)≤ε/4:=by
      have hh := (lt_div_iff₀ (show 0<4*(D+d+1) by positivity)).mp hnq
      nlinarith
    have hcard' := mul_le_mul_of_nonneg_left hnd hqnon
    have hcancel : d*Real.log n/Real.log n=d:=mul_div_cancel_right₀ _ hlogn.ne'
    rw [add_div,add_div,add_div,add_div,add_div,mul_div_assoc,add_div,hcancel]
    -- linear inequality after distributing q n
    rw [mul_add]
    rw [add_div,add_div,add_div] at hne
    nlinarith
  have hsum:=hdiff.add (hp.const_mul d)
  simpa only [sub_add_cancel,zero_add] using hsum

#print axioms critical_left_entropy_limit
end FractalFiniteInfoEntropy
