import FractalFiniteInfoEntropyJointPhysical

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Actual critical grouped joint spectral entropy, proved by a single
logarithmic slow/fast/shell partition and the existing collision and
Shannon scale. The finite atomic CLT supplies the leading probability. -/
theorem critical_joint_entropy_limit {I:ℕ→Type*}
    [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)] [∀ n,Nonempty (I n)]
    (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:(n:ℕ)→I n→ℝ) (a:(n:ℕ)→I n→ℂ) (Z:(n:ℕ)→I n→ℝ)
    (T scale c:ℕ→ℝ) (γ s C d C0 D:ℝ)
    (hγ:0<γ) (hC:0≤C) (hd:0≤d) (hC0:0≤C0) (hD:0≤D)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1)
    (hT:∀ n,0<T n) (hscale:∀ᶠ n in atTop,0<scale n) (hc:∀ n,0<c n)
    (hE:∀ n,Function.Injective (E n))
    (hcol:∀ᶠ n in atTop,∑ i,Complex.normSq (a n i)^2≤Real.exp (C0-d*Real.log n))
    (hH:∀ᶠ n in atTop,entropy (fun i=>Complex.normSq (a n i))≤d*Real.log n+C0)
    (hcard:∀ᶠ n in atTop,Real.log (Fintype.card (I n):ℝ)/Real.log n≤D)
    (hlog:∀ᶠ n in atTop,∀ i,T n* |E n i|=Real.exp (scale n*(Z n i+s)))
    (hgap:∀ n i j,i≠j → c n*max |E n i| |E n j|≤|E n i-E n j|)
    (hsmall:∀ u,‖timingChar ν u-1‖≤C* |u|)
    (hlarge:∀ u,u≠0 → ‖timingChar ν u‖≤C/|u|)
    (herror:∀ m:ℝ,0<m → Tendsto (fun n=>entropyError (Fintype.card (I n)) (logKernelError C (c n) (scale n) m)/Real.log n) atTop (𝓝 0))
    (hZ:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (Z n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 (scaledProb stdGauss γ))) :
    Tendsto (fun n=>spectralEntropy (timedDensity ν (E n) (a n) (T n))
      (timedDensity_psd ν (E n) (a n) (T n)).isHermitian/Real.log n) atTop
      (𝓝 (d*((scaledProb stdGauss γ:Measure ℝ).real (Ioi (-s))))) := by
  letI:=scaledGauss_atomless γ hγ.ne'
  let p:=fun n=>∑ i,if 0<Z n i+s then Complex.normSq (a n i) else 0
  let H:=fun n=>spectralEntropy (timedDensity ν (E n) (a n) (T n)) (timedDensity_psd ν (E n) (a n) (T n)).isHermitian
  have hp : Tendsto p atTop (𝓝 ((scaledProb stdGauss γ:Measure ℝ).real (Ioi (-s)))) := by
    have ht:=atomic_set_CLT a Z ha _ hZ (Ioi (-s)) measurableSet_Ioi (by rw [frontier_Ioi,measure_singleton])
    apply ht.congr
    intro n
    unfold p
    apply sum_congr rfl
    intro i _
    have he:Z n i∈Ioi (-s) ↔ 0<Z n i+s:=by simp only [Set.mem_Ioi]; constructor <;> intro h <;> linarith
    simp [he]
  have hdiff : Tendsto (fun n=>H n/Real.log n-d*p n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htol:0<ε/(4*(D+d+1)):=div_pos hε (by positivity)
    obtain ⟨m,hm,hqm⟩:=atomless_strip_small (scaledProb stdGauss γ) s (ε/(4*(D+d+1))) htol
    let q:=fun n=>∑ i,if |Z n i+s|<m then Complex.normSq (a n i) else 0
    have hqCLT : Tendsto q atTop (𝓝 ((scaledProb stdGauss γ:Measure ℝ).real (Ioo (-s-m) (-s+m)))) := by
      have hfront : (scaledProb stdGauss γ:Measure ℝ) (frontier (Ioo (-s-m) (-s+m)))=0:=by
        rw [frontier_Ioo (by linarith : -s-m< -s+m)]
        have hh : ({-s-m,-s+m}:Set ℝ)={-s-m}∪{-s+m}:=by ext; simp [or_comm]
        rw [hh]; exact measure_union_null (measure_singleton _) (measure_singleton _)
      apply (atomic_set_CLT a Z ha _ hZ _ measurableSet_Ioo hfront).congr
      intro n
      unfold q
      apply sum_congr rfl
      intro i _
      have he:Z n i∈Ioo (-s-m) (-s+m) ↔ |Z n i+s|<m:=by
        rw [abs_lt]
        simp only [Set.mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      simp [he]
    have hqsmall : ∀ᶠ n in atTop,q n<ε/(4*(D+d+1)) :=
      hqCLT.eventually (gt_mem_nhds ((measureReal_mono (μ:=(scaledProb stdGauss γ:Measure ℝ)) (Set.Ioo_subset_Icc_self (a:=-s-m) (b:=-s+m))).trans_lt hqm))
    have hocc:∀ᶠ n in atTop,∀ t:Fin 3,0<partMass (a n) (jointLogClass s m∘Z n) t:=by
      rw [eventually_all]
      intro t
      obtain ⟨u,v,huv,hf⟩:=jointLog_contains_interval s m hm t
      filter_upwards [finite_interval_eventually_pos (fun n i=>Complex.normSq (a n i)) Z
        (fun _ _=>Complex.normSq_nonneg _) ha γ hγ hZ u v huv] with n hn
      apply hn.trans_le
      unfold partMass
      apply sum_le_sum
      intro i _
      by_cases hh:u<Z n i∧Z n i<v
      · simp [hh,hf _ hh.1 hh.2]
      · simp only [hh,ite_false]
        exact ite_nonneg (Complex.normSq_nonneg _) le_rfl
    have hconst : Tendsto (fun n:ℕ=>(Real.log 3+2*C0+2)/Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have ht:=hconst.add (herror m hm)
    rw [add_zero] at ht
    have herrors:= ht.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
    filter_upwards [hocc,hscale,hcol,hH,hcard,hlog,hqsmall,herrors,eventually_gt_atTop 1] with n
      hno hns hnc hnH hnd hnl hnq hne hn
    have hlogn:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast hn)
    have hfin:=jointLog_entropy_residual ν (E n) (a n) (Z n)
      (T n) (scale n) s m (c n) C (d*Real.log n) C0 (hT n) hns hm (hc n) hC
      (mul_nonneg hd hlogn.le) hC0 (ha n) (hE n) hnc hnH hnl
      (hgap n) hsmall hlarge hno
    dsimp only at hfin
    change |H n-p n*(d*Real.log n)|≤Real.log 3+
      q n*(Real.log (Fintype.card (I n):ℝ)+d*Real.log n)+
      entropyError (Fintype.card (I n)) (logKernelError C (c n) (scale n) m)+2*C0+2 at hfin
    have hdiv:=div_le_div_of_nonneg_right hfin hlogn.le
    rw [Real.dist_eq,sub_zero]
    have heq : H n/Real.log n-d*p n=(H n-p n*(d*Real.log n))/Real.log n := by field_simp
    rw [heq,abs_div,abs_of_nonneg hlogn.le]
    apply lt_of_le_of_lt hdiv
    have hqnon:0≤q n:=sum_nonneg fun j _=>ite_nonneg (Complex.normSq_nonneg _) le_rfl
    have hqbound : q n*(D+d)≤ε/4:=by
      have hh := (lt_div_iff₀ (show 0<4*(D+d+1) by positivity)).mp hnq
      nlinarith
    have hcard' := mul_le_mul_of_nonneg_left hnd hqnon
    have hcancel : d*Real.log n/Real.log n=d:=mul_div_cancel_right₀ _ hlogn.ne'
    rw [add_div,add_div,add_div,add_div,mul_div_assoc,add_div,hcancel,mul_add]
    rw [add_div,add_div] at hne
    nlinarith
  have hsum:=hdiff.add (hp.const_mul d)
  simpa only [sub_add_cancel,zero_add] using hsum

#print axioms critical_joint_entropy_limit
end FractalFiniteInfoEntropy
