import FractalFiniteInfoGap

/-! Transfers the tail limit of a four-draw sum of minima to all actual
fixed scaled gap-threshold probabilities. Equal-energy terms are allowed
as an exceptional law with vanishing mass. This is the exact moving
threshold argument for T6's Gaussian purity profile. -/
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped Topology
namespace FractalFiniteInfo

lemma lawMass_exception {X:Type*} [Fintype X] (w:X→ℝ)
    (P Q Z:X→Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred Z]
    (hw:∀ i,0≤w i) (h:∀ i,P i→Q i∨Z i) :
    lawMass w P≤lawMass w Q+lawMass w Z := by
  unfold lawMass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi:P i
  · rcases h i hi with hq|hz
    · rw [if_pos hi,if_pos hq]
      by_cases hz:Z i <;> simp [hz,hw]
    · rw [if_pos hi,if_pos hz]
      by_cases hq:Q i <;> simp [hq,hw]
  · rw [if_neg hi]
    exact add_nonneg (by split <;> first | exact hw i | exact le_rfl)
      (by split <;> first | exact hw i | exact le_rfl)

lemma log_threshold (gap center scale z u:ℝ)
    (hg:gap≠0) (hs:0<scale) (hu:0<u) :
    Real.exp (center+z*scale)*|gap|≤u ↔
      z-Real.log u/scale ≤ (logMagnitude gap-center)/scale := by
  unfold logMagnitude
  rw [←Real.log_le_log_iff (mul_pos (Real.exp_pos _) (abs_pos.mpr hg)) hu,
      Real.log_mul (Real.exp_ne_zero _) (abs_ne_zero.mpr hg),Real.log_exp]
  rw [sub_div,←sub_div,le_div_iff₀ hs,sub_mul,div_mul_cancel₀ _ hs.ne']
  constructor <;> intro h <;> linarith

/-- Abstract version of the moving threshold argument: the proxy tail
function H is continuous at the chosen z. All nonzero gaps are uniformly
close to that proxy at the normalized logarithmic scale, and the
discarded equality events have vanishing weight. -/
theorem gap_threshold_transfer {X:ℕ→Type*} [∀ n,Fintype (X n)]
    (w g Xproxy:(n:ℕ)→X n→ℝ) (center scale err:ℕ→ℝ)
    (z:ℝ) (H:ℝ→ℝ) (hw:∀ n i,0≤w n i)
    (hs:∀ n,0<scale n)
    (hscale:Tendsto scale atTop atTop)
    (herr:Tendsto err atTop (𝓝 0))
    (hclose:∀ n i,g n i≠0→
      |(logMagnitude (g n i)-center n)/scale n-Xproxy n i|≤err n)
    (hzero:Tendsto (fun n=>lawMass (w n) (fun i=>g n i=0)) atTop (𝓝 0))
    (htail:∀ y:ℝ,Tendsto
      (fun n=>lawMass (w n) (fun i=>y≤Xproxy n i)) atTop (𝓝 (H y)))
    (hH:ContinuousAt H z) (u:ℝ) (hu:0<u) :
    Tendsto (fun n=>lawMass (w n)
      (fun i=>Real.exp (center n+z*scale n)*|g n i|≤u)) atTop (𝓝 (H z)) := by
  let A:=fun n=>lawMass (w n) (fun i=>Real.exp (center n+z*scale n)*|g n i|≤u)
  let Z:=fun n=>lawMass (w n) (fun i=>g n i=0)
  let tail:=fun (y:ℝ) n=>lawMass (w n) (fun i=>y≤Xproxy n i)
  have hshift:Tendsto (fun n=>Real.log u/scale n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hsandwich (δ:ℝ) (hd:0<δ) :
      ∀ᶠ n in atTop, tail (z+2*δ) n-Z n≤A n ∧ A n≤tail (z-2*δ) n+Z n := by
    filter_upwards [herr.eventually (eventually_le_nhds hd),
      hshift.abs.eventually (eventually_le_nhds hd)] with n he hsh
    have hsh':|Real.log u/scale n|≤δ := by simpa using hsh
    have h1: tail (z+2*δ) n≤ A n+Z n := by
      apply lawMass_exception _ _ _ _ (hw n)
      intro i hi
      by_cases hz:g n i=0
      · exact Or.inr hz
      · left
        apply (log_threshold _ _ _ _ _ hz (hs n) hu).mpr
        have hh:=abs_le.mp ((hclose n i hz).trans he)
        have hsh2:=abs_le.mp hsh'
        linarith
    have h2: A n≤tail (z-2*δ) n+Z n := by
      apply lawMass_exception _ _ _ _ (hw n)
      intro i hi
      by_cases hz:g n i=0
      · exact Or.inr hz
      · left
        have hp: z-Real.log u/scale n ≤ (logMagnitude (g n i)-center n)/scale n :=
          (log_threshold _ _ _ _ _ hz (hs n) hu).mp hi
        have hh:=abs_le.mp ((hclose n i hz).trans he)
        have hsh2:=abs_le.mp hsh'
        linarith
    exact ⟨by linarith,h2⟩
  change Tendsto A atTop (𝓝 (H z))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨d,hd,hD⟩:=Metric.continuousAt_iff.mp hH ((H z-a)/2) (by linarith)
    let δ:=d/4
    have hδ:0<δ:=by dsimp [δ]; positivity
    have hnear : dist (z+2*δ) z < d := by
      rw [Real.dist_eq,show z+2*δ-z=2*δ by ring,abs_of_nonneg (by positivity)]
      dsimp [δ]; linarith
    have htmp:=hD hnear
    rw [Real.dist_eq] at htmp
    have hlim: a<H (z+2*δ) := by linarith [neg_abs_le (H (z+2*δ)-H z)]
    have ht: Tendsto (fun n=>tail (z+2*δ) n-Z n) atTop (𝓝 (H (z+2*δ))) := by
      simpa [tail,Z] using (htail (z+2*δ)).sub hzero
    filter_upwards [ht.eventually (lt_mem_nhds hlim),hsandwich δ hδ] with n hn hs'
    exact hn.trans_le hs'.1
  · intro a ha
    obtain ⟨d,hd,hD⟩:=Metric.continuousAt_iff.mp hH ((a-H z)/2) (by linarith)
    let δ:=d/4
    have hδ:0<δ:=by dsimp [δ]; positivity
    have hnear : dist (z-2*δ) z < d := by
      rw [Real.dist_eq,show z-2*δ-z= -(2*δ) by ring,abs_neg,abs_of_nonneg (by positivity)]
      dsimp [δ]; linarith
    have htmp:=hD hnear
    rw [Real.dist_eq] at htmp
    have hlim: H (z-2*δ)<a := by linarith [le_abs_self (H (z-2*δ)-H z)]
    have ht: Tendsto (fun n=>tail (z-2*δ) n+Z n) atTop (𝓝 (H (z-2*δ))) := by
      simpa [tail,Z] using (htail (z-2*δ)).add hzero
    filter_upwards [ht.eventually (gt_mem_nhds hlim),hsandwich δ hδ] with n hn hs'
    exact hs'.2.trans_lt hn

#print axioms lawMass_exception
#print axioms log_threshold
#print axioms gap_threshold_transfer
end FractalFiniteInfo
