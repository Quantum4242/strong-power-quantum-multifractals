import FractalFisherLocalSmall

/-! Global small-ball squeeze from finitely many regular points.
Compactness eliminates non-flat phase regions, and the local disks
are translated exactly under Lebesgue measure. -/
noncomputable section
open Real Set Filter MeasureTheory Finset
open scoped Topology ENNReal
namespace FractalFisher
variable {I:Type*} [Fintype I]

def globalSublevel (K:Set ℂ) (f:ℂ→ℝ) (s:ℝ) : Set ℂ :=
  {z∈K | f z≤s}

def chartSublevel (f:ℂ→ℝ) (c:ℂ) (δ s:ℝ) : Set ℂ :=
  {z | ‖z-c‖≤δ ∧ f z≤s}

def shiftedSublevel (f:ℂ→ℝ) (c:ℂ) (δ s:ℝ) : Set ℂ :=
  {z | ‖z‖≤δ ∧ f (z+c)≤s}

lemma chart_eq_shift (f:ℂ→ℝ) (c:ℂ) (δ s:ℝ) :
    volume (chartSublevel f c δ s)=volume (shiftedSublevel f c δ s) := by
  have h : chartSublevel f c δ s =
      (fun z : ℂ => -c+z) ⁻¹' shiftedSublevel f c δ s := by
    ext z
    simp [chartSublevel,shiftedSublevel,show -c+z=z-c by abel]
  rw [h,measure_preimage_add]

theorem finite_chart_squeeze (K:Set ℂ) (hK:IsCompact K)
    (f:ℂ→ℝ) (hf:Continuous f) (hn:∀ z, 0≤f z)
    (c:I→ℂ) (δ:I→ℝ) (hδ:∀ i,0<δ i)
    (hzeros:∀ z∈K, f z=0→ ∃ i, z=c i)
    (hsub:∀ i, Metric.closedBall (c i) (δ i) ⊆K)
    (hdisj:∀ i j, i≠j → δ i+δ j < ‖c i-c j‖) :
    ∀ᶠ s:ℝ in 𝓝[>] 0, (volume (globalSublevel K f s)).toReal =
      ∑ i, (volume (shiftedSublevel f (c i) (δ i) s)).toReal := by
  let U : Set ℂ := ⋃ i, Metric.ball (c i) (δ i)
  have hU : IsOpen U := isOpen_iUnion fun i=>Metric.isOpen_ball
  have hloc := compact_sublevel_localizes K hK f hf hn U hU (by
    intro z hz hz0
    obtain ⟨i,rfl⟩ := hzeros z hz hz0
    exact mem_iUnion.mpr ⟨i,Metric.mem_ball_self (hδ i)⟩)
  filter_upwards [hloc] with s hs
  have hUnion : globalSublevel K f s = ⋃ i, chartSublevel f (c i) (δ i) s := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hz)
      refine mem_iUnion.mpr ⟨i,?_⟩
      exact ⟨by simpa [dist_eq_norm] using (Metric.mem_ball.mp hi).le,hz.2⟩
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.mp hz
      exact ⟨hsub i (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hi.1)),hi.2⟩
  have hpair : Pairwise (fun i j=>Disjoint (chartSublevel f (c i) (δ i) s) (chartSublevel f (c j) (δ j) s)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have hh : ‖c i-c j‖≤‖c i-z‖+‖z-c j‖ := by
      rw [←show (c i-z)+(z-c j)=c i-c j by abel]
      exact norm_add_le _ _
    rw [norm_sub_rev (c i) z] at hh
    exact (not_le_of_gt (hdisj i j hij)) (hh.trans (add_le_add hi.1 hj.1))
  have hm (i:I) : MeasurableSet (chartSublevel f (c i) (δ i) s) := by
    unfold chartSublevel
    exact (measurableSet_le (show Measurable (fun z : ℂ => ‖z-c i‖) from by fun_prop) measurable_const).inter
      (measurableSet_le hf.measurable measurable_const)
  rw [hUnion,measure_iUnion hpair hm,tsum_fintype,ENNReal.toReal_sum]
  · simp only [chart_eq_shift]
  · intro i hi
    have hmono : chartSublevel f (c i) (δ i) s ⊆K := fun z hz=>
      hsub i (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hz.1))
    exact ne_top_of_le_ne_top hK.measure_ne_top (measure_mono hmono)

#print axioms finite_chart_squeeze
end FractalFisher
