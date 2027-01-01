import FractalOverlapScale

/-! Sharp squeezing in the Fisher radius parameter, retaining the constant
d^{d/2}; it does not require differentiability of the prior. -/
noncomputable section
open Classical Filter Set
open scoped Topology
namespace FractalOverlap

lemma radius_value_squeeze (d:ℝ) (hd:0<d) (F:ℕ→ℝ)
    (hL:∀ a:ℝ,0<a→a<Real.sqrt d→∃ L:ℕ→ℝ,
      Tendsto L atTop (𝓝 (a^d)) ∧ ∀ᶠ n in atTop,L n≤F n)
    (hU:∀ a:ℝ,Real.sqrt d<a→∃ U:ℕ→ℝ,
      Tendsto U atTop (𝓝 (a^d)) ∧ ∀ᶠ n in atTop,F n≤U n) :
    Tendsto F atTop (𝓝 ((Real.sqrt d)^d)) := by
  have hs:0<Real.sqrt d:=Real.sqrt_pos.mpr hd
  have hc:ContinuousAt (fun a:ℝ=>a^d) (Real.sqrt d):=
    Real.continuousAt_rpow_const (Real.sqrt d) d (Or.inl hs.ne')
  apply tendsto_order.2
  constructor
  · intro b hb
    have ht : Tendsto (fun a:ℝ=>a^d) (𝓝[<] Real.sqrt d) (𝓝 ((Real.sqrt d)^d)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have he : ∀ᶠ a:ℝ in 𝓝[<] Real.sqrt d, b<a^d:=ht.eventually (eventually_gt_nhds hb)
    have hpos: ∀ᶠ a:ℝ in 𝓝[<] Real.sqrt d,0<a:=
      mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds hs)
    have hlt: ∀ᶠ a:ℝ in 𝓝[<] Real.sqrt d,a<Real.sqrt d:=self_mem_nhdsWithin
    have hh : ∀ᶠ a:ℝ in 𝓝[<] Real.sqrt d,0<a ∧ a<Real.sqrt d ∧ b<a^d := by
      filter_upwards [hpos,hlt,he] with a ha ha' ha''; exact ⟨ha,ha',ha''⟩
    obtain ⟨a,ha,ha',ha''⟩:=hh.exists
    obtain ⟨L,hLt,hLe⟩:=hL a ha ha'
    filter_upwards [hLt.eventually (eventually_gt_nhds ha''),hLe] with n hn hne
    exact hn.trans_le hne
  · intro b hb
    have ht : Tendsto (fun a:ℝ=>a^d) (𝓝[>] Real.sqrt d) (𝓝 ((Real.sqrt d)^d)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have he : ∀ᶠ a:ℝ in 𝓝[>] Real.sqrt d,a^d<b:=ht.eventually (eventually_lt_nhds hb)
    have hgt: ∀ᶠ a:ℝ in 𝓝[>] Real.sqrt d,Real.sqrt d<a:=self_mem_nhdsWithin
    have hh : ∀ᶠ a:ℝ in 𝓝[>] Real.sqrt d,Real.sqrt d<a ∧ a^d<b := by
      filter_upwards [hgt,he] with a ha ha'; exact ⟨ha,ha'⟩
    obtain ⟨a,ha,ha'⟩:=hh.exists
    obtain ⟨U,hUt,hUe⟩:=hU a ha
    filter_upwards [hUt.eventually (eventually_lt_nhds ha'),hUe] with n hn hne
    exact hne.trans_lt hn

#print axioms radius_value_squeeze
end FractalOverlap
