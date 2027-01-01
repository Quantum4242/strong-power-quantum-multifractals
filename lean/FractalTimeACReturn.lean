import FractalTimeGroupedSpatialTV
import FractalTimeBlockMatch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalProduct FractalDensitySpectrum FractalWindowKernel
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem coherentWord_source {K:Type*} [Fintype K] (U:Matrix V V ℂ) (x:V) (P:(K→V)→Prop):
    coherentWord U x P (fun _=>x)=
      ((∑ w:K→V,if P w then prob (fun i=>Complex.normSq (U x i)) w else 0:ℝ):ℂ) := by
  unfold coherentWord prob
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro w hw
  by_cases h:P w <;> simp [h,Complex.mul_conj,Complex.ofReal_prod]

theorem dephasedWord_source_bound (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (n:ℕ)
    (P:↥(energyLabels E n)→Prop):
    sectorProb U x E n P (fun _=>x)≤
    ∑ w:Fin n→V,∑ v:Fin n→V,if (∏ i,E (w i))=(∏ i,E (v i)) then
      prob (fun i=>Complex.normSq (U x i)) w*prob (fun i=>Complex.normSq (U x i)) v else 0 := by
  unfold sectorProb
  rw [wordGroup_dephase]
  unfold dephasedWord
  simp_rw [coherentWord_source,Complex.normSq_ofReal]
  let p:(Fin n→V)→ℝ:=prob (fun i=>Complex.normSq (U x i))
  let Q:(Fin n→V)→↥(energyLabels E n)→Prop:=fun w l=>P l∧(∏ i,E (w i))=l.val
  have h:=partition_block_collision p (prob_nonneg _ (fun _=>Complex.normSq_nonneg _)) Q
    (fun w=>∏ i,E (w i))
    (fun i k l hk hl=>Subtype.ext (hk.2.symm.trans hl.2))
    (fun i j k hi hj=>hi.2.trans hj.2.symm)
  have hclass : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  rw [hclass]
  convert h using 1
  · apply sum_congr rfl
    intro l hl
    rw [pow_two]

theorem critical_fast_return_zero (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (he:∀ i,U x i≠0→E i≠0):
    Tendsto (fun n=>sectorProb U x E n (fastLabel (fun i=>Complex.normSq (U x i)) E c s n) (fun _=>x)) atTop (𝓝 0) := by
  have h:=product_collision_zero (fun i=>Complex.normSq (U x i)) E
    (fun _=>Complex.normSq_nonneg _) hu hv (fun i hi=>he i (fun h=>hi (by simp [h])))
  apply squeeze_zero _ _ h
  · intro n
    unfold sectorProb
    exact sum_nonneg fun l _=>by split_ifs <;> simp [Complex.normSq_nonneg]
  · intro n
    exact dephasedWord_source_bound U x E n _

theorem critical_hybrid_return (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (hc:∀ n,0<c n) (he:∀ i,U x i≠0→E i≠0):
    Tendsto (fun n=>hybridPosition U x E c s n (fun _=>x)) atTop
      (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal)^2)) := by
  let p:V→ℝ:=fun i=>Complex.normSq (U x i)
  have hslow:=critical_slow_mass p E (fun _=>Complex.normSq_nonneg _) hu hv
    (fun i hi=>he i (fun h=>hi (by simp [p,h]))) c hc s
  have hfast:=critical_fast_return_zero U x E c s hu hv he
  have h: Tendsto (fun n=>(∑ w:Fin n→V,if criticalCut p E c s n w then prob p w else 0)^2+
    sectorProb U x E n (fastLabel p E c s n) (fun _=>x)) atTop
      (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal)^2)):=by
    simpa [criticalCut] using (hslow.pow 2).add hfast
  apply h.congr
  intro n
  unfold hybridPosition hybridProb
  rw [wordGroup_mask,coherentWord_source,Complex.normSq_ofReal]
  have hclass : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  rw [hclass]
  simp [criticalCut,p,slowLabel,energyLabelOf,sectorProb,pow_two]

theorem critical_grouped_window_return (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (hc:∀ n,0<c n) (he:∀ i,U x i≠0→E i≠0)
    (g:ℝ→ℝ) (hg:∫ t,g t=1)
    (herr:Tendsto (fun n=>∑ y:Fin n→V,‖criticalGroupedWindow U x E c s g n y-
      criticalGroupedHybrid U x E c s g n y‖) atTop (𝓝 0)):
    Tendsto (fun n=>(criticalGroupedWindow U x E c s g n (fun _=>x)).re) atTop
      (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal)^2)) := by
  have hhy:=critical_hybrid_return U x E c s hu hv hc he
  have herror:Tendsto (fun n=>|(criticalGroupedWindow U x E c s g n (fun _=>x)).re-
    hybridPosition U x E c s n (fun _=>x)|) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ herr
    · exact Eventually.of_forall fun n=>abs_nonneg _
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h := single_le_sum
        (f:=fun y:Fin n→V=>‖criticalGroupedWindow U x E c s g n y-criticalGroupedHybrid U x E c s g n y‖)
        (fun y _=>norm_nonneg _) (mem_univ (fun _=>x))
      rw [criticalGroupedHybrid_eq U x E c s hc g hg n hn] at h
      have hh: |(criticalGroupedWindow U x E c s g n (fun _=>x)).re-hybridPosition U x E c s n (fun _=>x)|≤
        ‖criticalGroupedWindow U x E c s g n (fun _=>x)-(hybridPosition U x E c s n (fun _=>x):ℂ)‖ := by
          simpa using Complex.abs_re_le_norm (criticalGroupedWindow U x E c s g n (fun _=>x)-
            (hybridPosition U x E c s n (fun _=>x):ℂ))
      exact hh.trans h
  have hdiff:Tendsto (fun n=>(criticalGroupedWindow U x E c s g n (fun _=>x)).re-
    hybridPosition U x E c s n (fun _=>x)) atTop (𝓝 0):=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using herror)
  have h:=hdiff.add hhy
  simp only [zero_add] at h
  exact h.congr (fun n=>sub_add_cancel _ _)

#print axioms coherentWord_source
#print axioms dephasedWord_source_bound
#print axioms critical_fast_return_zero
#print axioms critical_hybrid_return
#print axioms critical_grouped_window_return
end FractalTimeGrouping
