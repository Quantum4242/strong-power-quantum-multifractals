import FractalSymbolicHausdorffUpper

/-! Mass distribution principle in the actual symbolic metric, including
singletons and all arbitrary small sets in the Hausdorff cover. -/
noncomputable section
open Classical Finset Filter MeasureTheory Set Metric FractalCylinder
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 500000
namespace FractalLatent

local instance : MetricSpace Words := symbolicMetric

lemma edist_firstDiff {x y:Words} (h:x≠y):
    edist x y=(1/4:ℝ≥0∞)^(PiNat.firstDiff x y) := by
  rw [edist_dist]
  change ENNReal.ofReal (symbolDist x y)=_
  unfold symbolDist rawDist
  rw [PiNat.dist_eq_of_ne h,←pow_mul,Nat.mul_comm,pow_mul,show (1/2:ℝ)^2=1/4 by norm_num]
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

lemma radius_pos (n:ℕ):0<(1/4:ℝ≥0∞)^n := ENNReal.pow_pos (by norm_num) _

lemma edist_radius_ge_index {x y:Words} (h:x≠y) {N:ℕ}
    (hd:edist x y≤(1/4:ℝ≥0∞)^N) : N≤PiNat.firstDiff x y := by
  rw [edist_firstDiff h] at hd
  by_contra! hn
  have hh:(1/4:ℝ≥0)^N < (1/4:ℝ≥0)^(PiNat.firstDiff x y) :=
    pow_right_strictAnti₀ (by norm_num) (by norm_num) hn
  have hh' : (1/4:ℝ≥0∞)^N < (1/4:ℝ≥0∞)^(PiNat.firstDiff x y) := by
    have hbase:((1/4:ℝ≥0):ℝ≥0∞)=1/4 := by norm_num
    rw [←hbase,←ENNReal.coe_pow,←ENNReal.coe_pow]
    exact ENNReal.coe_lt_coe.mpr hh
  exact (not_lt_of_ge hd) hh' 

lemma cyl_contains_of_firstDiff {s:Set Words} {x:Words} (hx:x∈s) (n:ℕ)
    (h:∀ y∈s,x≠y→n≤PiNat.firstDiff x y):
    s⊆wordCyl (wordPrefix n x) := by
  intro y hy
  by_cases he:x=y
  · subst y; rfl
  · show wordPrefix n y=wordPrefix n x
    funext i
    exact (PiNat.apply_eq_of_lt_firstDiff (lt_of_lt_of_le i.isLt (h y hy he))).symm

theorem cylinder_mass_distribution (ν:Measure Words) (A:Set Words) (hA:MeasurableSet A)
    (ha:ν A≠0) (b:ℝ) (hb:0<b) (N:ℕ)
    (hν:∀ x∈A,∀ n≥N,ν (wordCyl (wordPrefix n x))≤((1/4:ℝ≥0∞)^n)^b):
    μH[b] A≠0 := by
  let r:ℕ→ℝ≥0∞:=fun n=>(1/4)^n
  have hz:Tendsto (fun n=>(r n)^b) atTop (𝓝 0) := by
    have hr:Tendsto r atTop (𝓝 0):= ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    simpa [Function.comp_def,ENNReal.zero_rpow_of_pos hb] using
      (ENNReal.continuous_rpow_const (y:=b)).tendsto 0 |>.comp hr
  have hsing (x:Words) (hx:x∈A):ν {x}=0 := by
    have hh:∀ n≥N,ν {x}≤(r n)^b := by
      intro n hn
      refine (measure_mono ?_).trans (hν x hx n hn)
      intro y hy
      have he:y=x:=Set.mem_singleton_iff.mp hy
      subst y; rfl
    have hle:ν {x}≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds hz (eventually_atTop.mpr ⟨N,hh⟩)
    exact le_antisymm hle bot_le
  have hmass:(ν.restrict A)≤μH[b] := by
    apply Measure.le_hausdorffMeasure b (ν.restrict A) (r N) (radius_pos N)
    intro s hs
    rw [Measure.restrict_apply' hA]
    by_cases he:(s∩A).Nonempty
    · obtain ⟨x,hx⟩:=he
      let pred:ℕ→Prop:=fun n=>∃ y∈s∩A,∃ h:x≠y,PiNat.firstDiff x y=n
      by_cases hnon:∃ n,pred n
      · let n:=Nat.find hnon
        obtain ⟨y,hy,hxy,hyN⟩:=Nat.find_spec hnon
        have hdist:edist x y≤ediam s:=edist_le_ediam_of_mem hx.1 hy.1
        have hn:N≤n := by
          change N≤Nat.find hnon
          rw [←hyN]
          exact edist_radius_ge_index hxy (hdist.trans hs)
        have hd:r n≤ediam s:=by simpa [r,edist_firstDiff hxy,hyN] using hdist
        refine (measure_mono (cyl_contains_of_firstDiff hx n ?_)).trans ((hν x hx.2 n hn).trans (ENNReal.rpow_le_rpow hd hb.le))
        intro z hz hxz
        exact Nat.find_min' hnon ⟨z,hz,hxz,rfl⟩
      · have hsub:s∩A⊆{x}:=by
          intro y hy
          by_contra hn
          have hxy:x≠y:=by intro h; exact hn (Set.mem_singleton_iff.mpr h.symm)
          exact hnon ⟨_,y,hy,hxy,rfl⟩
        have hh:=measure_mono (μ:=ν) hsub
        rw [hsing x hx.2] at hh
        exact hh.trans bot_le
    · rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]
      exact bot_le
  intro hzA
  have hh:=Measure.le_iff.mp hmass A hA
  rw [Measure.restrict_apply_self,hzA] at hh
  exact ha (le_antisymm hh bot_le)

theorem cylinder_dimension_lower (ν:Measure Words) (A:Set Words) (hA:MeasurableSet A)
    (ha:ν A≠0) (b:ℝ≥0) (hb:0<b) (N:ℕ)
    (hν:∀ x∈A,∀ n≥N,ν (wordCyl (wordPrefix n x))≤((1/4:ℝ≥0∞)^n)^(b:ℝ)):
    (b:ℝ≥0∞)≤dimH A :=
  le_dimH_of_hausdorffMeasure_ne_zero (cylinder_mass_distribution ν A hA ha b (by exact_mod_cast hb) N hν)

#print axioms cylinder_mass_distribution
#print axioms cylinder_dimension_lower
end FractalLatent
