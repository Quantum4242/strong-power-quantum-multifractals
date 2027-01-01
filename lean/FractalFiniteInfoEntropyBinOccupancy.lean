import FractalFiniteInfoEntropyBinPositive

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo
set_option backward.isDefEq.respectTransparency false

lemma logBin_center_eq (l w:ℝ) (k:ℕ) (hw:0<w) (r:Fin (k+2)) (hr:binGood r)
    (y:ℝ) (hlo:binLo l w r≤y) (hhi:y<binHi l w r) :
    logBin l w k hw y=r := by
  have hpos:0<r.val:=hr.1
  have hle:r.val≤k:=hr.2
  have h0 : ¬y<l := by
    unfold binLo at hlo
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (r.val-1)) hw.le]
  have h1:¬l+k*w≤y:=by
    unfold binHi binLo at hhi
    have hr' : ((r.val-1:ℕ):ℝ)+1=r.val := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1≤r.val))
    have hc : (r.val:ℝ)≤k:=by exact_mod_cast hle
    nlinarith
  unfold logBin
  rw [dif_neg h0,dif_neg h1]
  apply Fin.ext
  simp only [Fin.val_mk]
  have hz:0≤(y-l)/w:=div_nonneg (sub_nonneg.mpr (le_of_not_gt h0)) hw.le
  have hf:⌊(y-l)/w⌋₊=r.val-1:= (Nat.floor_eq_iff hz).2 ⟨by
    rw [le_div_iff₀ hw]
    unfold binLo at hlo
    linarith,by
    rw [div_lt_iff₀ hw]
    unfold binHi binLo at hhi
    nlinarith⟩
  rw [hf]
  omega

/-- Every clipped log-bin contains a nonempty open interval. This gives
eventual strict positivity of all fixed bins directly from scalar CLT. -/
lemma logBin_contains_interval (l w:ℝ) (k:ℕ) (hw:0<w) (r:Fin (k+2)) :
    ∃ u v:ℝ,u<v ∧ ∀ y,u<y → y<v → logBin l w k hw y=r := by
  by_cases h0:r.val=0
  · refine ⟨l-1,l,by linarith,fun y _ hy=>?_⟩
    rw [logBin,dif_pos hy]
    exact Fin.ext h0.symm
  by_cases h1:r.val=k+1
  · refine ⟨l+k*w,l+k*w+1,by linarith,fun y hy _=>?_⟩
    have hfirst:¬y<l:=by
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hw.le]
    rw [logBin,dif_neg hfirst,dif_pos hy.le]
    exact Fin.ext h1.symm
  have hg:binGood r:=⟨by omega,by omega⟩
  refine ⟨binLo l w r,binHi l w r,by simp [binHi,hw],fun y hy hz=>logBin_center_eq l w k hw r hg y hy.le hz⟩

lemma localClass_contains_interval (l w s m:ℝ) (k:ℕ) (hw:0<w) (hm:0<m)
    (r:Fin (k+2)) (hr:binGood r) (t:Fin 3) :
    ∃ u v:ℝ,u<v ∧ ∀ x,u<x → x<v → localBinClass l w s m r x=t := by
  have hgap : -m-binHi l w r-s < m-binLo l w r-s := by unfold binHi; linarith
  fin_cases t
  · refine ⟨-m-binHi l w r-s-1,-m-binHi l w r-s,by linarith,fun x _ hx=>?_⟩
    have hslow:x+binHi l w r+s≤ -m:=by linarith
    simp [localBinClass,hr,hslow]
  · refine ⟨m-binLo l w r-s,m-binLo l w r-s+1,by linarith,fun x hx _=>?_⟩
    have hslow:¬x+binHi l w r+s≤ -m:=by unfold binHi at *; linarith
    have hfast:m≤x+binLo l w r+s:=by linarith
    simp [localBinClass,hr,hslow,hfast]
  · refine ⟨-m-binHi l w r-s,m-binLo l w r-s,hgap,fun x hx hy=>?_⟩
    have hslow:¬x+binHi l w r+s≤ -m:=by linarith
    have hfast:¬m≤x+binLo l w r+s:=by linarith
    simp [localBinClass,hr,hslow,hfast]

/-- Full eventual positivity of the explicit fixed log bins and every
local slow/fast/shell sector in central bins, from the actual weak CLT. -/
theorem bins_eventually_positive {I:ℕ→Type*} [∀ n,Fintype (I n)]
    (a:(n:ℕ)→I n→ℂ) (X:(n:ℕ)→I n→ℝ)
    (hs:∀ n,∑ i,Complex.normSq (a n i)=1)
    (c:ℝ) (hc:0<c)
    (hCLT:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n)
      (fun i=>Complex.normSq_nonneg _) (hs n)) atTop (𝓝 (scaledProb stdGauss c)))
    (l w s m:ℝ) (k:ℕ) (hw:0<w) (hm:0<m) :
    (∀ᶠ n in atTop,∀ r,0<partMass (a n) (logBin l w k hw∘X n) r) ∧
    (∀ᶠ n in atTop,∀ (r:Fin (k+2)),binGood r → ∀ t,0<partMass (a n) (fun i=>localBinClass l w s m r (X n i)) t) := by
  have hp (f:ℝ→Fin (k+2)) (r:Fin (k+2))
      (h:∃ u v:ℝ,u<v ∧ ∀ y,u<y → y<v → f y=r) :
      ∀ᶠ n in atTop,0<partMass (a n) (f∘X n) r := by
    obtain ⟨u,v,huv,hf⟩:=h
    filter_upwards [finite_interval_eventually_pos (fun n i=>Complex.normSq (a n i)) X
      (fun _ _=>Complex.normSq_nonneg _) hs c hc hCLT u v huv] with n hn
    apply hn.trans_le
    unfold partMass
    apply sum_le_sum
    intro i _
    by_cases hh:u<X n i∧X n i<v
    · simp [hh,hf _ hh.1 hh.2]
    · simp only [hh,ite_false]
      exact ite_nonneg (Complex.normSq_nonneg _) le_rfl
  constructor
  · rw [eventually_all]
    intro r
    exact hp _ r (logBin_contains_interval l w k hw r)
  · rw [eventually_all]
    intro r
    by_cases hg:binGood r
    · filter_upwards [show ∀ᶠ n in atTop,∀ t:Fin 3,
        0<partMass (a n) (fun i=>localBinClass l w s m r (X n i)) t from by
          rw [eventually_all]
          intro t
          obtain ⟨u,v,huv,hf⟩:=localClass_contains_interval l w s m k hw hm r hg t
          filter_upwards [finite_interval_eventually_pos (fun n i=>Complex.normSq (a n i)) X
            (fun _ _=>Complex.normSq_nonneg _) hs c hc hCLT u v huv] with n hn
          apply hn.trans_le
          unfold partMass
          apply sum_le_sum
          intro i _
          by_cases hh:u<X n i∧X n i<v
          · simp [hh,hf _ hh.1 hh.2]
          · simp only [hh,ite_false]
            exact ite_nonneg (Complex.normSq_nonneg _) le_rfl] with n hn _
      exact hn
    · exact Filter.Eventually.of_forall fun n h=>False.elim (hg h)

#print axioms logBin_contains_interval
#print axioms localClass_contains_interval
#print axioms bins_eventually_positive
end FractalFiniteInfoEntropy
