import FractalFiniteInfoEntropyBinCLT

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo
set_option backward.isDefEq.respectTransparency false

lemma real_tail_small (μ:ProbabilityMeasure ℝ) (ε:ℝ) (hε:0<ε) :
    ∃ N:ℕ, ((μ:Measure ℝ).real {x:ℝ | (N:ℝ)≤|x|})<ε := by
  let A:=fun n:ℕ=>{x:ℝ | (n:ℝ)≤|x|}
  have he : (⋂ n,A n)=∅:=by
    ext x
    simp only [Set.mem_iInter,Set.mem_empty_iff_false,iff_false]
    intro hh
    obtain ⟨n,hn⟩:=exists_nat_gt |x|
    exact (not_le_of_gt hn) (hh n)
  have ht:=tendsto_measure_iInter_atTop (μ:=(μ:Measure ℝ)) (fun n=> (show MeasurableSet (A n) from by
    exact measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet)
      (show Antitone A from fun n m h=> fun x hx=>by change (n:ℝ)≤|x|; exact le_trans (by exact_mod_cast h) hx)
      ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at ht
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hr' : Tendsto (fun n=>(μ:Measure ℝ).real (A n)) atTop (𝓝 0) := by simpa [Measure.real,Function.comp_def,A] using hr
  exact (hr'.eventually (gt_mem_nhds hε)).exists

lemma atomless_strip_small (μ:ProbabilityMeasure ℝ) [NullSingletonClass (μ:Measure ℝ)]
    (s ε:ℝ) (hε:0<ε) :
    ∃ d:ℝ,0<d ∧ ((μ:Measure ℝ).real (Icc (-s-d) (-s+d)))<ε := by
  let A:=fun n:ℕ=>Icc (-s-1/((n:ℝ)+1)) (-s+1/((n:ℝ)+1))
  have he : (⋂ n,A n)={-s}:=by
    ext x
    simp only [Set.mem_iInter,Set.mem_singleton_iff]
    constructor
    · intro hx
      have hh : ∀ n:ℕ, |x+s|≤1/((n:ℝ)+1) := by
        intro n
        exact abs_le.mpr ⟨by have :=(hx n).1; linarith,
          by have :=(hx n).2; linarith⟩
      have hzero : |x+s|=0 := by
        apply le_antisymm _ (abs_nonneg _)
        by_contra! hpos
        obtain ⟨n,hn⟩:=exists_nat_gt (1/|x+s|)
        have h1 := (div_lt_iff₀ hpos).mp hn
        have h2 := (le_div_iff₀ (by positivity:0<(n:ℝ)+1)).mp (hh n)
        nlinarith
      have hsum := abs_eq_zero.mp hzero
      linarith
    · intro hx n
      subst x
      have hn : 0≤1/((n:ℝ)+1):=by positivity
      exact ⟨by linarith,by linarith⟩
  have hm : Antitone A := by
    intro n m hnm
    have hd : 1/((m:ℝ)+1)≤1/((n:ℝ)+1):=div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    exact Icc_subset_Icc (by linarith) (by linarith)
  have ht:=tendsto_measure_iInter_atTop (μ:=(μ:Measure ℝ)) (fun n=>measurableSet_Icc.nullMeasurableSet)
      hm ⟨0,measure_ne_top _ _⟩
  rw [he,measure_singleton] at ht
  have hr:=(ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hr' : Tendsto (fun n=>(μ:Measure ℝ).real (A n)) atTop (𝓝 0):=by simpa [Measure.real,Function.comp_def,A] using hr
  obtain ⟨n,hn⟩:=(hr'.eventually (gt_mem_nhds hε)).exists
  exact ⟨1/((n:ℝ)+1),by positivity,hn⟩

/-- A concrete fixed bin configuration with arbitrarily small limiting
tail + joint strip mass for two nondegenerate normal block laws. -/
theorem bin_tolerance_exists (α β s ε:ℝ) (hβ:0<β) (hε:0<ε) :
    ∃ (l w m:ℝ) (k:ℕ),0<w ∧ 0<m ∧
      ((scaledProb stdGauss β:Measure ℝ).real (Iio l∪Ici (l+k*w)))+
      ((sumLaw (scaledProb stdGauss α) (scaledProb stdGauss β):Measure ℝ).real
        (Ioo (-s-(m+w)) (-s+(m+w))))<ε := by
  let μ:=scaledProb stdGauss β
  let κ:=sumLaw (scaledProb stdGauss α) μ
  letI:=sumLaw_scaled_atomless α β hβ
  obtain ⟨N,hN⟩:=real_tail_small μ (ε/2) (by positivity)
  obtain ⟨d,hd,hdsmall⟩:=atomless_strip_small κ s (ε/2) (by positivity)
  let w:=d/2
  have hw:0<w:=by dsimp [w]; positivity
  obtain ⟨k,hk⟩:=exists_nat_gt ((2*(N:ℝ))/w)
  have hkw:2*(N:ℝ)<k*w:=(div_lt_iff₀ hw).mp hk
  refine ⟨-(N:ℝ),w,w,k,hw,hw,?_⟩
  have htail : Iio (-(N:ℝ))∪Ici (-(N:ℝ)+k*w) ⊆ {x:ℝ | (N:ℝ)≤|x|}:=by
    intro x hx
    rcases hx with hx|hx
    · change x < -(N:ℝ) at hx
      exact (by linarith [neg_le_abs x,hx]: (N:ℝ)≤|x|)
    · change -(N:ℝ)+k*w≤x at hx
      exact (by linarith [le_abs_self x,hx]: (N:ℝ)≤|x|)
  have hstrip : Ioo (-s-(w+w)) (-s+(w+w))⊆Icc (-s-d) (-s+d):=by
    intro x hx
    change -s-d≤x ∧ x≤-s+d
    obtain ⟨hlo,hhi⟩:=hx
    dsimp [w] at *
    constructor <;> linarith
  have h1 := measureReal_mono (μ:=(μ:Measure ℝ)) htail
  have h2 := measureReal_mono (μ:=(κ:Measure ℝ)) hstrip
  linarith

#print axioms real_tail_small
#print axioms atomless_strip_small
#print axioms bin_tolerance_exists
end FractalFiniteInfoEntropy
