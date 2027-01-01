import FractalFiniteInfoRenyiBinGeometry
import FractalFiniteInfoRenyiPhysicalBins
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo

theorem logBins_uniform_mass {I:ℕ→Type*} [∀ n,Fintype (I n)]
    (a:(n:ℕ)→I n→ℂ) (X:(n:ℕ)→I n→ℝ)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1)
    (c l w:ℝ) (hc:0<c) (k:ℕ) (hw:0<w)
    (hCLT:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 (scaledProb stdGauss c))):
    ∃ m:ℝ,0<m ∧ ∀ᶠ n in atTop,∀ i:Fin (k+2),m≤partMass (a n) (logBin l w k hw∘X n) i:=by
  have hfor (i:Fin (k+2)):∃ m:ℝ,0<m ∧ ∀ᶠ n in atTop,m≤partMass (a n) (logBin l w k hw∘X n) i:=by
    obtain ⟨u,v,huv,hf⟩:=logBin_contains_interval l w k hw i
    obtain ⟨m,hm,hM⟩:=finite_interval_uniform_pos (fun n i=>Complex.normSq (a n i)) X
      (fun _ _=>Complex.normSq_nonneg _) ha c hc hCLT u v huv
    refine ⟨m,hm,?_⟩
    filter_upwards [hM] with n hn
    apply hn.trans
    unfold partMass
    apply sum_le_sum
    intro j _
    by_cases hh:u<X n j∧X n j<v
    · simp [hh,hf _ hh.1 hh.2]
    · exact (by rw [if_neg hh]; exact ite_nonneg (Complex.normSq_nonneg _) le_rfl)
  choose m hm hM using hfor
  obtain ⟨i,_,hi⟩:=exists_min_image univ m (by simp: (univ:Finset (Fin (k+2))).Nonempty)
  refine ⟨m i,hm i,?_⟩
  have ht:∀ᶠ n in atTop,∀ j:Fin (k+2),m j≤partMass (a n) (logBin l w k hw∘X n) j:=eventually_all.2 hM
  exact ht.mono fun n hn j=>(hi j (mem_univ j)).trans (hn j)

variable {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,DecidableEq (S n)] [∀ n,Nonempty (S n)]
    [∀ n,Fintype (R n)] [∀ n,DecidableEq (R n)] [∀ n,Nonempty (R n)]

/-- Real two-sided Gaussian rectangle partition: fast and slow total
masses approach the limiting Gaussian survival and its complement,
and all fixed marginal bins have a common positive mass lower bound. -/
theorem rectangular_bin_CLT
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ) (X:(n:ℕ)→S n→ℝ) (Y:(n:ℕ)→R n→ℝ)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (σA σB z ε:ℝ) (hA:0<σA) (hB:0<σB) (hε:0<ε)
    (hX:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 (scaledProb stdGauss σA)))
    (hY:Tendsto (fun n=>specProb (fun j=>Complex.normSq (b n j)) (Y n) (fun _=>Complex.normSq_nonneg _) (hb n)) atTop (𝓝 (scaledProb stdGauss σB))):
    ∃ (l w m mA mB:ℝ) (k:ℕ) (hw:0<w),0<m ∧ 0<mA ∧ 0<mB ∧
      (∀ᶠ n in atTop,∀ i:Fin (k+2),mA≤partMass (a n) (logBin l w k hw∘X n) i) ∧
      (∀ᶠ n in atTop,∀ j:Fin (k+2),mB≤partMass (b n) (logBin l w k hw∘Y n) j) ∧
      (∀ᶠ n in atTop,
       ((sumLaw (scaledProb stdGauss σA) (scaledProb stdGauss σB):Measure ℝ).real (Ioi (-z)))-ε ≤
          rectangleMass (a n) (b n) (logBin l w k hw∘X n) (logBin l w k hw∘Y n) (rectangleFast l w z m) ∧
       1-((sumLaw (scaledProb stdGauss σA) (scaledProb stdGauss σB):Measure ℝ).real (Ioi (-z)))-ε ≤
          rectangleMass (a n) (b n) (logBin l w k hw∘X n) (logBin l w k hw∘Y n) (rectangleSlow l w z m)):=by
  let μ:=scaledProb stdGauss σA
  let κ:=scaledProb stdGauss σB
  let σLaw:=sumLaw μ κ
  letI := scaledGauss_atomless σA hA.ne'
  letI := scaledGauss_atomless σB hB.ne'
  letI := sumLaw_scaled_atomless σA σB hB
  obtain ⟨N1,hN1⟩:=real_tail_small μ (ε/12) (by positivity)
  obtain ⟨N2,hN2⟩:=real_tail_small κ (ε/12) (by positivity)
  obtain ⟨d,hd,hdsmall⟩:=atomless_strip_small σLaw z (ε/12) (by positivity)
  let N:=max N1 N2
  let l:ℝ:= -(N:ℝ)
  let w:=d/3
  have hw:0<w:=by dsimp [w]; positivity
  obtain ⟨k,hk⟩:=exists_nat_gt ((2*(N:ℝ))/w)
  have hkw:2*(N:ℝ)<k*w:=(div_lt_iff₀ hw).mp hk
  let Tail:=Iio l∪Ici (l+k*w)
  let Strip:=Ioo (-z-(w+2*w)) (-z+(w+2*w))
  have htail1:Tail⊆{x:ℝ | (N1:ℝ)≤|x|}:=by
    intro x hx
    change (N1:ℝ)≤|x|
    have hN:(N1:ℝ)≤N:=by exact_mod_cast le_max_left N1 N2
    rcases hx with hx|hx
    · change x< -(N:ℝ) at hx; linarith [neg_le_abs x]
    · change -(N:ℝ)+k*w≤x at hx; linarith [le_abs_self x]
  have htail2:Tail⊆{x:ℝ | (N2:ℝ)≤|x|}:=by
    intro x hx
    change (N2:ℝ)≤|x|
    have hN:(N2:ℝ)≤N:=by exact_mod_cast le_max_right N1 N2
    rcases hx with hx|hx
    · change x< -(N:ℝ) at hx; linarith [neg_le_abs x]
    · change -(N:ℝ)+k*w≤x at hx; linarith [le_abs_self x]
  have hstrip:Strip⊆Icc (-z-d) (-z+d):=by
    intro x hx
    change -z-d≤x ∧ x≤-z+d
    obtain ⟨hlo,hhi⟩:=hx
    dsimp [w] at *
    constructor <;> linarith
  have hsmall1 := (measureReal_mono (μ:=(μ:Measure ℝ)) htail1).trans_lt hN1
  have hsmall2 := (measureReal_mono (μ:=(κ:Measure ℝ)) htail2).trans_lt hN2
  have hsmall3 := (measureReal_mono (μ:=(σLaw:Measure ℝ)) hstrip).trans_lt hdsmall
  have hfront (ρ:ProbabilityMeasure ℝ) [NullSingletonClass (ρ:Measure ℝ)]:(ρ:Measure ℝ) (frontier Tail)=0:=by
    unfold Tail
    apply measure_mono_null ((frontier_union_subset (Iio l) (Ici (l+k*w))).trans (union_subset_union inter_subset_left inter_subset_right))
    rw [frontier_Iio,frontier_Ici]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hfrS:(σLaw:Measure ℝ) (frontier Strip)=0:=by
    unfold Strip
    rw [frontier_Ioo (by linarith : -z-(w+2*w)< -z+(w+2*w))]
    rw [show ({-z-(w+2*w),-z+(w+2*w)}:Set ℝ)={-z-(w+2*w)}∪{-z+(w+2*w)} by ext; simp [or_comm]]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hT1:=atomic_set_CLT a X ha μ hX Tail (measurableSet_Iio.union measurableSet_Ici) (hfront μ)
  have hT2:=atomic_set_CLT b Y hb κ hY Tail (measurableSet_Iio.union measurableSet_Ici) (hfront κ)
  have hS:=pairProb_CLT a b X Y ha hb μ κ hX hY Strip measurableSet_Ioo hfrS
  have hF:=pairProb_fast_CLT a b X Y ha hb σA σB z hB hX hY
  have hS' : Tendsto (fun n=>pairProb (a n) (b n) (fun i j=>|X n i+Y n j+z|<w+2*w)) atTop
      (𝓝 ((σLaw:Measure ℝ).real Strip)):=by
    apply hS.congr
    intro n
    unfold pairProb
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have he:X n i+Y n j∈Strip↔ |X n i+Y n j+z|<w+2*w:=by
      unfold Strip
      rw [abs_lt]
      simp only [Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    simp only [he]
  obtain ⟨mA,hmA,hf⟩:=logBins_uniform_mass a X ha σA l w hA k hw hX
  obtain ⟨mB,hmB,hg⟩:=logBins_uniform_mass b Y hb σB l w hB k hw hY
  refine ⟨l,w,w,mA,mB,k,hw,hw,hmA,hmB,hf,hg,?_⟩
  filter_upwards [hT1.eventually (eventually_lt_nhds (hsmall1.trans (by linarith:ε/12<ε/6))),
    hT2.eventually (eventually_lt_nhds (hsmall2.trans (by linarith:ε/12<ε/6))),
    hS'.eventually (eventually_lt_nhds (hsmall3.trans (by linarith:ε/12<ε/6))),
    hF.eventually (eventually_lt_nhds (show (σLaw:Measure ℝ).real (Ioi (-z))<(σLaw:Measure ℝ).real (Ioi (-z))+ε/3 by linarith)),
    hF.eventually (eventually_gt_nhds (show (σLaw:Measure ℝ).real (Ioi (-z))-ε/3<(σLaw:Measure ℝ).real (Ioi (-z)) by linarith))] with n h1 h2 h3 h4 h5
  simp only [Tail,Set.mem_union,Set.mem_Iio,Set.mem_Ici] at h1 h2
  dsimp [σLaw,μ,κ] at h4 h5
  have h:=rectangle_mass_approx (a n) (b n) (X n) (Y n) (ha n) (hb n) l w z w k hw hw
  dsimp only at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩
#print axioms logBins_uniform_mass
#print axioms rectangular_bin_CLT
end FractalFiniteInfoEntropy
