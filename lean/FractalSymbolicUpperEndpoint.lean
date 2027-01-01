import FractalSymbolicHausdorffUpper

noncomputable section
open Classical Finset Filter MeasureTheory Set Metric FractalSwitch
open scoped Topology ENNReal
namespace FractalCylinder
local instance : MetricSpace Words := symbolicMetric

lemma heavy_of_rate {n:ℕ} (p:Word (n+1)→ℝ) (hp:∀ w,0<p w)
    (w:Word (n+1)) (b:ℝ) (h:localRate n (p w)≤b) :
    heavy (n+1) p b w := by
  let r:ℝ:=(1/4)^(n+1)
  have hr:0<r := by positivity
  have he:ENNReal.ofReal r=(1/4:ℝ≥0∞)^(n+1) := by
    unfold r
    rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  unfold heavy
  rw [←he,ENNReal.ofReal_rpow_of_pos hr]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hr _) (hp w)).mp
  rw [Real.log_rpow hr]
  have hlog:Real.log r= -((n:ℝ)+1)*Real.log 4 := by
    unfold r
    rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]
    push_cast
    ring
  rw [hlog]
  have hden:0<((n:ℝ)+1)*Real.log 4:=by positivity
  have hh: -Real.log (p w)≤b*(((n:ℝ)+1)*Real.log 4) := (div_le_iff₀ hden).mp h
  linarith

def levelSet (p:(n:ℕ)→Word n→ℝ) (a:ℝ) : Set Words :=
  {x | Tendsto (fun n=>localRate n (p (n+1) (wordPrefix (n+1) x))) atTop (𝓝 a)}

theorem levelSet_dim_upper (p:(n:ℕ)→Word n→ℝ) (hp:∀ n w,0<p n w)
    (hm:∀ n,∑ w,p n w=1) (a:ℝ) (ha:0≤a) :
    dimH (levelSet p a)≤ENNReal.ofReal a := by
  apply dimH_le
  intro d htop
  by_contra! hlt
  have had : a<(d:ℝ) := by
    exact (ENNReal.ofReal_lt_coe_iff ha).mp hlt
  let b := (a+(d:ℝ))/2
  have hb : a<b := by unfold b; linarith
  have hb' : 0≤b := ha.trans hb.le
  have hbd:b<(d:ℝ) := by unfold b; linarith
  let A (N:ℕ) : Set Words := {x | ∀ n≥N,heavy n (p n) b (wordPrefix n x)}
  have hass : levelSet p a⊆⋃ N,A N := by
    intro x hx
    have ht : Tendsto (fun n=>localRate n (p (n+1) (wordPrefix (n+1) x))) atTop (𝓝 a) := hx
    obtain ⟨N,hN⟩:=eventually_atTop.mp (ht.eventually (eventually_lt_nhds hb))
    refine mem_iUnion.mpr ⟨N+1,?_⟩
    intro n hn
    obtain ⟨m,rfl⟩:∃ m,n=m+1 := ⟨n-1,by omega⟩
    exact heavy_of_rate (p (m+1)) (hp _) _ b (hN m (by omega)).le
  have hnull : ∀ N, μH[(d:ℝ)] (A N)=0 :=
    fun N=>cylinder_upper_cost p (fun n w=>(hp n w).le) hm b d hb' hbd N
  have hz : μH[(d:ℝ)] (⋃ N,A N)=0 := measure_iUnion_null hnull
  have hh := measure_mono (μ:=μH[(d:ℝ)]) hass
  rw [htop,hz] at hh
  exact ENNReal.top_ne_zero (le_antisymm hh bot_le)

#print axioms heavy_of_rate
#print axioms levelSet_dim_upper
end FractalCylinder
