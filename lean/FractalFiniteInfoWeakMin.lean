import FractalFiniteInfoEndToEnd
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Independent block laws induce a continuous map on probability
measures for the sum of the two independent minima, with an atomless
limit whenever each block limit is atomless. This is the weak
convergence step in the four-Gaussian purity profile. -/
noncomputable section
open Classical Set MeasureTheory Filter
open scoped Topology ENNReal
namespace FractalFiniteInfo
open ProbabilityMeasure
set_option maxHeartbeats 700000

def minLaw (μ:ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  (μ.prod μ).map (fun p:ℝ×ℝ=>min p.1 p.2)

def sumLaw (μ ν:ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  (μ.prod ν).map (fun p:ℝ×ℝ=>p.1+p.2)

def sumMinLaw (μ ν:ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  sumLaw (minLaw μ) (minLaw ν)

theorem continuous_minLaw : Continuous minLaw := by
  unfold minLaw
  exact (ProbabilityMeasure.continuous_map (f:=fun p:ℝ×ℝ=>min p.1 p.2)
    (by fun_prop)).comp (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))

theorem continuous_sumLaw : Continuous (fun p:ProbabilityMeasure ℝ×ProbabilityMeasure ℝ=>sumLaw p.1 p.2) := by
  unfold sumLaw
  exact (ProbabilityMeasure.continuous_map (f:=fun p:ℝ×ℝ=>p.1+p.2)
    (by fun_prop)).comp ProbabilityMeasure.continuous_prod

theorem continuous_sumMinLaw :
    Continuous (fun p:ProbabilityMeasure ℝ×ProbabilityMeasure ℝ=>sumMinLaw p.1 p.2) := by
  exact continuous_sumLaw.comp
    ((continuous_minLaw.comp continuous_fst).prodMk (continuous_minLaw.comp continuous_snd))

theorem minLaw_nullSingleton (μ:ProbabilityMeasure ℝ) [NullSingletonClass (μ:Measure ℝ)] :
    NullSingletonClass (minLaw μ:Measure ℝ) := by
  constructor
  intro x
  unfold minLaw
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  simp only [ProbabilityMeasure.toMeasure_prod]
  have hsub : (fun p:ℝ×ℝ=>min p.1 p.2) ⁻¹' {x} ⊆
      ({x} ×ˢ (univ:Set ℝ)) ∪ ((univ:Set ℝ) ×ˢ {x}) := by
    rintro ⟨a,b⟩ ha
    change min a b=x at ha
    by_cases hab:a≤b
    · rw [min_eq_left hab] at ha
      simp [ha]
    · rw [min_eq_right (le_of_not_ge hab)] at ha
      simp [ha]
  apply le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)) bot_le
  simp [Measure.prod_prod,measure_singleton]

theorem sumLaw_nullSingleton (μ ν:ProbabilityMeasure ℝ) [NullSingletonClass (ν:Measure ℝ)] :
    NullSingletonClass (sumLaw μ ν:Measure ℝ) := by
  constructor
  intro x
  unfold sumLaw
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  simp only [ProbabilityMeasure.toMeasure_prod]
  rw [Measure.prod_apply (measurableSet_singleton x |>.preimage (by fun_prop))]
  have h (a:ℝ): (Prod.mk a) ⁻¹' ((fun p:ℝ×ℝ=>p.1+p.2) ⁻¹' {x}) = {x-a} := by
    ext b
    simp only [mem_preimage,mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp_rw [h,measure_singleton,lintegral_zero]

theorem sumMinLaw_nullSingleton (μ ν:ProbabilityMeasure ℝ)
    [NullSingletonClass (ν:Measure ℝ)] : NullSingletonClass (sumMinLaw μ ν:Measure ℝ) := by
  letI:=minLaw_nullSingleton ν
  exact sumLaw_nullSingleton _ _

def survival (μ:ProbabilityMeasure ℝ) (z:ℝ) : ℝ := (μ:Measure ℝ).real (Ici z)

theorem survival_continuous (μ:ProbabilityMeasure ℝ) [NullSingletonClass (μ:Measure ℝ)] :
    Continuous (survival μ) := by
  rw [continuous_iff_continuousAt]
  intro z
  have h : IntegrableOn (fun _:ℝ=>(1:ℝ)) (Ici (z-1)) (μ:Measure ℝ) := by
    exact (integrable_const _).integrableOn
  have hcont:=h.continuousOn_Ici_primitive_Ici
  have hn:Ici (z-1)∈𝓝 z := by exact Ici_mem_nhds (by linarith)
  have hh:=hcont.continuousAt hn
  change ContinuousAt (fun b=>(μ:Measure ℝ).real (Ici b)) z
  simpa [Measure.real] using hh

theorem sumMin_survival_convergence (A B:ℕ→ProbabilityMeasure ℝ)
    (μ ν:ProbabilityMeasure ℝ) (hA:Tendsto A atTop (𝓝 μ)) (hB:Tendsto B atTop (𝓝 ν))
    [NullSingletonClass (ν:Measure ℝ)] (z:ℝ) :
    Tendsto (fun n=>survival (sumMinLaw (A n) (B n)) z) atTop
      (𝓝 (survival (sumMinLaw μ ν) z)) := by
  letI:=sumMinLaw_nullSingleton μ ν
  have h:=continuous_sumMinLaw.continuousAt.tendsto.comp (hA.prodMk_nhds hB)
  have ht:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (E:=Ici z) h (by rw [frontier_Ici,measure_singleton])
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

#print axioms continuous_sumMinLaw
#print axioms minLaw_nullSingleton
#print axioms sumLaw_nullSingleton
#print axioms sumMinLaw_nullSingleton
#print axioms survival_continuous
#print axioms sumMin_survival_convergence
end FractalFiniteInfo
