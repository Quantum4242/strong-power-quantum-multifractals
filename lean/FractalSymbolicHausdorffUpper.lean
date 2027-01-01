import FractalCylinderLimit
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The upper Hausdorff bound uses the actual cylinder metric, not box
counting of an adjacency picture. Heavy cylinders have a Hausdorff
cost bounded by their probabilities times a decaying scale factor. -/
noncomputable section
open Classical Finset Filter MeasureTheory Set Metric FractalSwitch
open scoped Topology ENNReal
set_option maxHeartbeats 600000
namespace FractalCylinder

abbrev Words := ℕ→Fin 4
def rawDist (x y:Words) : ℝ := @Dist.dist Words (PiNat.dist (E:=fun _=>Fin 4)) x y
def symbolDist (x y:Words) : ℝ := rawDist x y^2

lemma raw_nonneg (x y:Words) : 0≤rawDist x y := PiNat.dist_nonneg _ _
lemma raw_self (x:Words) : rawDist x x=0 := PiNat.dist_self _
lemma raw_comm (x y:Words) : rawDist x y=rawDist y x := PiNat.dist_comm _ _
lemma raw_ultra (x y z:Words) : rawDist x z≤max (rawDist x y) (rawDist y z) :=
    PiNat.dist_triangle_nonarch _ _ _

@[instance_reducible] def symbolicMetric : MetricSpace Words :=
  MetricSpace.ofDistTopology symbolDist
    (fun x=>by simp [symbolDist,raw_self])
    (fun x y=>by rw [symbolDist,symbolDist,raw_comm])
    (fun x y z=>by
      unfold symbolDist
      rcases le_total (rawDist x y) (rawDist y z) with h|h
      · have hh:=raw_ultra x y z
        rw [max_eq_right h] at hh
        nlinarith [raw_nonneg x z,raw_nonneg y z,sq_nonneg (rawDist x y),
          mul_le_mul hh hh (raw_nonneg x z) (raw_nonneg y z)]
      · have hh:=raw_ultra x y z
        rw [max_eq_left h] at hh
        nlinarith [raw_nonneg x z,raw_nonneg x y,sq_nonneg (rawDist y z),
          mul_le_mul hh hh (raw_nonneg x z) (raw_nonneg x y)])
    (fun s=>by
      have h: IsOpen s ↔ ∀ x∈s,∃ ε>0,∀ y,rawDist x y<ε→y∈s := PiNat.isOpen_iff_dist (E:=fun _=>Fin 4) s
      rw [h]
      constructor
      · intro hs x hx
        obtain ⟨ε,hε,he⟩:=hs x hx
        refine ⟨ε^2,by positivity,fun y hy=>he y ?_⟩
        unfold symbolDist at hy
        nlinarith [raw_nonneg x y]
      · intro hs x hx
        obtain ⟨ε,hε,he⟩:=hs x hx
        refine ⟨Real.sqrt ε,Real.sqrt_pos.2 hε,fun y hy=>he y ?_⟩
        unfold symbolDist
        nlinarith [Real.sq_sqrt hε.le,raw_nonneg x y,Real.sqrt_nonneg ε])
    (fun x y h=> PiNat.eq_of_dist_eq_zero x y (by change rawDist x y=0; have hh:rawDist x y^2=0:=h; nlinarith [raw_nonneg x y]))

local instance : MetricSpace Words := symbolicMetric

def wordPrefix (n:ℕ) (x:Words) : Word n := fun i=>x i.val
def wordCyl {n:ℕ} (y:Word n) : Set Words := {x|wordPrefix n x=y}

lemma radius_ediam (n:ℕ) (w:Word n) :
    Metric.ediam (wordCyl w)≤(1/4:ℝ≥0∞)^n := by
  rw [Metric.ediam_le_iff]
  intro x hx y hy
  have h : y∈PiNat.cylinder x n := by
    intro i hi
    exact (congrFun hy ⟨i,hi⟩).trans (congrFun hx ⟨i,hi⟩).symm
  have hr:rawDist y x≤(1/2:ℝ)^n := PiNat.mem_cylinder_iff_dist_le.mp h
  rw [raw_comm] at hr
  have hs : symbolDist x y≤(1/4:ℝ)^n := by
    unfold symbolDist
    have hh:=pow_le_pow_left₀ (raw_nonneg x y) hr 2
    rw [←pow_mul,Nat.mul_comm,pow_mul,show (1/2:ℝ)^2=1/4 by norm_num] at hh
    exact hh
  rw [edist_dist]
  change ENNReal.ofReal (symbolDist x y)≤_
  convert ENNReal.ofReal_le_ofReal hs using 1
  rw [ENNReal.ofReal_pow (by norm_num)]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

def heavy (n:ℕ) (p:Word n→ℝ) (b:ℝ) (w:Word n) : Prop :=
  ((1/4:ℝ≥0∞)^n)^b≤ENNReal.ofReal (p w)

/-- The level sets satisfying an eventual lower probability bound
have Hausdorff measure zero in every strictly larger dimension. -/
theorem cylinder_upper_cost (p:(n:ℕ)→Word n→ℝ)
    (hp:∀ n w,0≤p n w) (hm:∀ n,∑ w,p n w=1)
    (b d:ℝ) (hb:0≤b) (hd:b<d) (N:ℕ) :
    μH[d] {x:Words|∀ n≥N,heavy n (p n) b (wordPrefix n x)}=0 := by
  let A : Set Words := {x|∀ n≥N,heavy n (p n) b (wordPrefix n x)}
  let r : ℕ→ℝ≥0∞ := fun n=>(1/4)^n
  let t (n:ℕ) (w:Word n) : Set Words := if heavy n (p n) b w then wordCyl w else ∅
  have hr:Tendsto r atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hdiam : ∀ n w, Metric.ediam (t n w)≤r n := by
    intro n w; unfold t
    split
    · exact radius_ediam _ _
    · simp
  have hcover:∀ n≥N,A⊆⋃ w,t n w := by
    intro n hn x hx
    apply mem_iUnion.mpr
    exact ⟨wordPrefix n x,by simp [t,hx n hn,wordCyl]⟩
  have hμ:=Measure.hausdorffMeasure_le_liminf_sum d A r hr t
    (Eventually.of_forall hdiam) (eventually_ge_atTop N |>.mono hcover)
  have hcost (n:ℕ): (∑ w:Word n,Metric.ediam (t n w)^d)≤(r n)^(d-b) := by
    calc
      _≤∑ w:Word n, ENNReal.ofReal (p n w)*(r n)^(d-b) := by
        apply sum_le_sum
        intro w _
        by_cases h:heavy n (p n) b w
        · rw [show t n w=wordCyl w by simp [t,h]]
          refine (ENNReal.rpow_le_rpow (radius_ediam n w) (by linarith : 0≤d)).trans ?_
          change (r n)^d≤_
          calc
            _=(r n)^b*(r n)^(d-b) := by rw [←ENNReal.rpow_add_of_nonneg b (d-b) hb (sub_nonneg.mpr hd.le)]; congr 1; ring
            _≤_:=by gcongr; exact h
        · simp [t,h,ENNReal.zero_rpow_of_pos (show 0<d by linarith)]
      _=(r n)^(d-b) := by
        rw [←sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun w _=>hp n w),hm,ENNReal.ofReal_one,one_mul]
  have hz:Tendsto (fun n=>(r n)^(d-b)) atTop (𝓝 0) := by
    have h:= (ENNReal.continuous_rpow_const (y:=d-b)).tendsto 0
    simpa [Function.comp_def,ENNReal.zero_rpow_of_pos (sub_pos.mpr hd)] using h.comp hr
  have hl := Filter.liminf_le_liminf (f:=atTop) (Eventually.of_forall hcost)
  rw [hz.liminf_eq] at hl
  exact le_antisymm (hμ.trans hl) bot_le

#print axioms symbolicMetric
#print axioms radius_ediam
#print axioms cylinder_upper_cost
end FractalCylinder
