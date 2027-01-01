import FractalFiniteInfoGapTransfer

/-! The physical finite-window mean-purity Gaussian profile is reduced
to precisely the four-draw spectral log-magnitude tail convergence and
the relative arithmetic gaps. All timing integration and limit passage
after the CLT are discharged, including exact energy equality terms. -/
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped Topology
namespace FractalFiniteInfo

theorem observedPurity_log_profile {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,Fintype (R n)]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (E:(n:ℕ)→S n→ℝ) (F:(n:ℕ)→R n→ℝ)
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ)
    (center scale c d:ℕ→ℝ) (z:ℝ) (H:ℝ→ℝ)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1)
    (hb:∀ n,∑ i,Complex.normSq (b n i)=1)
    (hE:∀ n i,E n i≠0) (hF:∀ n i,F n i≠0)
    (hc:∀ n,0<c n) (hd:∀ n,0<d n) (hs:∀ n,0<scale n)
    (hscale:Tendsto scale atTop atTop)
    (hgapE:∀ n i j,E n i≠E n j→c n*max |E n i| |E n j|≤|E n i-E n j|)
    (hgapF:∀ n i j,F n i≠F n j→d n*max |F n i| |F n j|≤|F n i-F n j|)
    (herr:Tendsto (fun n=>(2*Real.log 2+|Real.log (c n)|+|Real.log (d n)|)/scale n) atTop (𝓝 0))
    (hcollA:Tendsto (fun n=>collisionProb (E n) (a n)) atTop (𝓝 0))
    (hcollB:Tendsto (fun n=>collisionProb (F n) (b n)) atTop (𝓝 0))
    (htail:∀ y:ℝ,Tendsto
      (fun n=>lawMass (qMass (a n) (b n))
        (fun i=>y≤(qProxy (E n) (F n) i-center n)/scale n)) atTop (𝓝 (H y)))
    (hH:ContinuousAt H z) :
    Tendsto (fun n=>observedPurity ν (E n) (F n) (a n) (b n)
      (Real.exp (center n+z*scale n))) atTop (𝓝 (H z:ℂ)) := by
  apply observedPurity_profile ν hac E F a b _ _ ha hb
  intro u hu
  have hzero:Tendsto
      (fun n=>lawMass (qMass (a n) (b n)) (fun i=>qGap (E n) (F n) i=0)) atTop (𝓝 0) := by
    simp_rw [zero_gap_mass _ _ _ _ (ha _) (hb _)]
    simpa using (hcollA.add hcollB).sub (hcollA.mul hcollB)
  exact gap_threshold_transfer
    (fun n=>qMass (a n) (b n)) (fun n=>qGap (E n) (F n))
    (fun n i=>(qProxy (E n) (F n) i-center n)/scale n)
    center scale _ z H (fun n=>qMass_nonneg _ _) hs hscale herr
    (fun n i hi=>by
      rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (hs n)]
      exact div_le_div_of_nonneg_right
        (qGap_log_error (E n) (F n) i (c n) (d n) (hc n) (hd n) (hE n) (hF n)
          (hgapE n) (hgapF n) hi) (hs n).le)
    hzero htail hH u hu |>.congr (fun n=>by simp only [abs_mul,abs_of_pos (Real.exp_pos _)])

#print axioms observedPurity_log_profile
end FractalFiniteInfo
