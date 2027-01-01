import FractalTimePrefixCLT

/-! The actual fast dephased sector has the Cesàro fixed-prefix marginal,
scaled by its asymptotic Gaussian mass. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Classical Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix ComplexConjugate Topology ENNReal
namespace FractalTimeGrouping
open FractalProduct FractalEmpirical FractalTimeCLT FractalIIDMoments
variable {V:Type*} [Fintype V] [DecidableEq V]

lemma gaussian_mass_reflect (s:ℝ) :
    (gaussianReal 0 1 (Iic s)).toReal=1-(gaussianReal 0 1 (Iic (-s))).toReal := by
  let μ:=gaussianReal 0 1
  letI : NullSingletonClass μ:=nullSingletonClass_gaussianReal (by norm_num)
  have hmap : Measure.map (fun x:ℝ=>-x) μ=μ := by
    unfold μ; simpa using (gaussianReal_map_neg (μ:=0) (v:=1))
  have h : μ (Iic s)=μ (Ici (-s)) := by
    calc
      _ = (Measure.map (fun x:ℝ=>-x) μ) (Iic s) := by rw [hmap]
      _ = _ := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
        congr 1
        ext x
        simp [Set.mem_preimage,neg_le]
  change (μ (Iic s)).toReal=1-(μ (Iic (-s))).toReal
  rw [h,←measure_congr (Ioi_ae_eq_Ici (μ:=μ)),
    ←compl_Iic,measure_compl measurableSet_Iic (measure_ne_top _ _),measure_univ]
  have hh : μ (Iic (-s))≤1 := by
    rw [←measure_univ (μ:=μ)]
    exact measure_mono (subset_univ _)
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_sub_of_le hh (by norm_num)

theorem fast_prefix_marginal_limit (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hE:∀ i,E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ) (m:ℕ) (a:Fin m→V) :
    Tendsto (fun n=>∑ y:Fin n→V,sectorProb U x E (m+n)
      (fastLabel (fun i=>Complex.normSq (U x i)) E c s (m+n))
      (splitWordEquiv (finSumFinEquiv (m:=m) (n:=n)) (a,y)))
      atTop (𝓝 ((1-(gaussianReal 0 1 (Iic (-s))).toReal)*dephasedPosition U x E m a)) := by
  let p : V→ℝ := fun i=>Complex.normSq (U x i)
  let e (n:ℕ) : Fin m⊕Fin n≃Fin (m+n) := finSumFinEquiv
  have hnon (l:↥(energyLabels E m)):l.val≠0 := by
    obtain ⟨w,hw,h⟩:=mem_image.mp l.property
    rw [←h]
    exact prod_ne_zero_iff.mpr (fun i _=>hE (w i))
  have hi (l:↥(energyLabels E m)) := fixed_prefix_fast_mass p E
    (fun i=>Complex.normSq_nonneg _) hu hv hE c hc s m l.val (hnon l)
  have hterm := tendsto_finsetSum (s:=(univ:Finset ↥(energyLabels E m)))
    (fun l _ => (hi l).mul_const (Complex.normSq (wordGroup U x E m a l)))
  have heq :
      (∑ l:↥(energyLabels E m),(gaussianReal 0 1 (Iic s)).toReal*
        Complex.normSq (wordGroup U x E m a l)) =
      (1-(gaussianReal 0 1 (Iic (-s))).toReal)*dephasedPosition U x E m a := by
    rw [←mul_sum,gaussian_mass_reflect]
    simp [dephasedPosition,sectorProb]
  rw [heq] at hterm
  apply hterm.congr
  intro n
  change _ = ∑ y:Fin n→V,sectorProb U x E (m+n) (fastLabel p E c s (m+n))
    (splitWordEquiv (e n) (a,y))
  rw [selected_suffix_trace U hU x E hE]
  unfold sectorProb
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_mul]
  apply sum_congr rfl
  intro z _
  simp only [fastLabel,Function.comp_apply,mulEnergyLabel]
  split_ifs <;> ring

#print axioms gaussian_mass_reflect
#print axioms fast_prefix_marginal_limit
end FractalTimeGrouping
