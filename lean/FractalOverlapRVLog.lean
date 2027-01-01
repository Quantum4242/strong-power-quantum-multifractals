import FractalOverlapRegularVariation
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalOverlap

lemma logSlope_of_increment (f:ℝ→ℝ) (a:ℝ) (hp: ∃ T:ℝ,AntitoneOn f (Ici T))
    (h:Tendsto (fun t=>f (t+1)-f t) atTop (𝓝 a)) :
    Tendsto (fun t=>f t/t) atTop (𝓝 a) := by
  have hn:Tendsto (fun n:ℕ=>f (n+1)-f n) atTop (𝓝 a):=by
    simpa [Function.comp_def] using h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hc:=hn.cesaro
  have htel (n:ℕ): (∑ i ∈ range n, (f (i+1)-f i))=f n-f 0:=by
    simpa only [Nat.cast_succ, Nat.cast_zero] using sum_range_sub (fun n:ℕ=>f n) n
  simp_rw [htel] at hc
  have hz:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹*f 0) atTop (𝓝 0):=by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const (f 0)
  have hnat:Tendsto (fun n:ℕ=>f n/n) atTop (𝓝 a):=by
    rw [←add_zero a]
    apply (hc.add hz).congr
    intro n
    ring
  have hfloor:=tendsto_nat_floor_atTop (α:=ℝ)
  have hu:Tendsto (fun t:ℝ=>f (⌊t⌋₊:ℕ)/t) atTop (𝓝 a):=by
    have ht:=(hnat.comp hfloor).mul (tendsto_nat_floor_div_atTop (R:=ℝ))
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards [hfloor.eventually (eventually_ge_atTop 1)] with t ht
    change f (⌊t⌋₊:ℕ)/(⌊t⌋₊:ℕ)*(((⌊t⌋₊:ℕ):ℝ)/t)=_
    have hn:(⌊t⌋₊:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one ht))
    field_simp
  have hnext:= (tendsto_add_atTop_nat 1).comp hfloor
  have hd:Tendsto (fun t:ℝ=>((⌊t⌋₊+1:ℕ):ℝ)/t) atTop (𝓝 1):=by
    have ht := (tendsto_nat_floor_div_atTop (R:=ℝ)).add tendsto_inv_atTop_zero
    rw [add_zero] at ht
    apply ht.congr
    intro t
    push_cast
    ring
  have hl:Tendsto (fun t:ℝ=>f ((⌊t⌋₊+1:ℕ):ℝ)/t) atTop (𝓝 a):=by
    have ht:=(hnat.comp hnext).mul hd
    rw [mul_one] at ht
    apply ht.congr
    intro t
    change f (↑(⌊t⌋₊+1):ℝ)/↑(⌊t⌋₊+1)*((↑(⌊t⌋₊+1):ℝ)/t)=_
    have hn:(↑(⌊t⌋₊+1):ℝ)≠0:=by positivity
    field_simp
  obtain ⟨T,hT⟩:=hp
  obtain ⟨N,hN⟩:=exists_nat_ge T
  have hineq:∀ᶠ t:ℝ in atTop, f ((⌊t⌋₊+1:ℕ):ℝ)/t ≤ f t/t ∧ f t/t ≤ f (⌊t⌋₊:ℕ)/t:=by
    filter_upwards [hfloor.eventually (eventually_ge_atTop N),eventually_gt_atTop (0:ℝ)] with t ht ht0
    have h₁:(⌊t⌋₊:ℝ)≤t:=Nat.floor_le ht0.le
    have h₂:t<↑(⌊t⌋₊+1):=by exact_mod_cast Nat.lt_floor_add_one t
    have h₃:T≤(⌊t⌋₊:ℝ):=hN.trans (by exact_mod_cast ht)
    change T ≤ (⌊t⌋₊:ℝ) at h₃
    exact ⟨div_le_div_of_nonneg_right (hT (h₃.trans h₁) ((h₃.trans h₁).trans h₂.le) h₂.le) ht0.le,
      div_le_div_of_nonneg_right (hT h₃ (h₃.trans h₁) h₁) ht0.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hineq.mono fun _ h=>h.1) (hineq.mono fun _ h=>h.2)
#print axioms logSlope_of_increment
end FractalOverlap
