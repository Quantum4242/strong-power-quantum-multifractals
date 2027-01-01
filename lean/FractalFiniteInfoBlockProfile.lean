import FractalFiniteInfoAtoms

/-! End-to-end mean-purity profile assuming only the two scalar block
CLTs (weak convergence of the normalized log-magnitude laws), relative
arithmetic gap bounds and a vanishing collision mass. The full joint
four-draw convergence is derived, not a premise. -/
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped Topology
namespace FractalFiniteInfo
set_option maxHeartbeats 900000

def normLog (E:V→ℝ) (m s:ℝ) (i:V) := (logMagnitude (E i)-m)/s

lemma normLog_min (x y m s:ℝ) (hs:0<s) :
    min ((x-m)/s) ((y-m)/s) = (min x y-m)/s := by
  by_cases h:x≤y
  · rw [min_eq_left h,min_eq_left]
    exact div_le_div_of_nonneg_right (sub_le_sub_right h _) hs.le
  · have h':y≤x := le_of_not_ge h
    rw [min_eq_right h',min_eq_right]
    exact div_le_div_of_nonneg_right (sub_le_sub_right h' _) hs.le

lemma normLog_proxy {S R:Type*} (E:S→ℝ) (F:R→ℝ) (m n s:ℝ) (hs:0<s) (x:GapQuad S R) :
    min (normLog E m s x.1.1) (normLog E m s x.1.2) +
      min (normLog F n s x.2.1) (normLog F n s x.2.2) =
      (qProxy E F x-(m+n))/s := by
  unfold normLog qProxy
  rw [normLog_min _ _ _ _ hs,normLog_min _ _ _ _ hs,←add_div]
  congr 1
  ring

theorem observedPurity_block_profile {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,Fintype (R n)]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (E:(n:ℕ)→S n→ℝ) (F:(n:ℕ)→R n→ℝ)
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ)
    (ma mb scale c d:ℕ→ℝ) (z:ℝ)
    (μA μB:ProbabilityMeasure ℝ) [NullSingletonClass (μB:Measure ℝ)]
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
    (hCLTa:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i))
      (normLog (E n) (ma n) (scale n)) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 μA))
    (hCLTb:Tendsto (fun n=>specProb (fun i=>Complex.normSq (b n i))
      (normLog (F n) (mb n) (scale n)) (fun _=>Complex.normSq_nonneg _) (hb n)) atTop (𝓝 μB)) :
    Tendsto (fun n=>observedPurity ν (E n) (F n) (a n) (b n)
      (Real.exp (ma n+mb n+z*scale n))) atTop (𝓝 (survival (sumMinLaw μA μB) z:ℂ)) := by
  letI:=sumMinLaw_nullSingleton μA μB
  apply observedPurity_log_profile ν hac E F a b (fun n=>ma n+mb n) scale c d z
    (survival (sumMinLaw μA μB)) ha hb hE hF hc hd hs hscale hgapE hgapF herr hcollA hcollB
  · intro y
    have h:=sumMin_survival_convergence _ _ μA μB hCLTa hCLTb y
    refine h.congr fun n=>?_
    rw [qMass_min_tail _ _ _ _ _ (ha n) (hb n)]
    unfold lawMass
    apply sum_congr rfl
    intro i _
    have he:=normLog_proxy (E n) (F n) (ma n) (mb n) (scale n) (hs n) i
    simp only [he]
  · exact (survival_continuous _).continuousAt

#print axioms normLog_proxy
#print axioms observedPurity_block_profile
end FractalFiniteInfo
