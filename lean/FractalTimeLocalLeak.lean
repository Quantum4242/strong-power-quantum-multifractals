import FractalTimeLogProfile

noncomputable section
open Finset Classical MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ComplexConjugate Topology
namespace FractalTimeCLT
open FractalEmpirical
variable {V:Type*} [Fintype V] [DecidableEq V]

def cutWeight (p:V→ℝ) (P:V→Prop) [DecidablePred P]:ℝ:=∑ i,if P i then p i else 0

theorem cutWeight_nonneg (p:V→ℝ) (hp:∀ i,0≤p i) (P:V→Prop) [DecidablePred P]:
    0≤cutWeight p P := by
  unfold cutWeight
  exact sum_nonneg fun i _=>by split_ifs <;> simp [hp]

theorem cutWeight_le_one (p:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (P:V→Prop) [DecidablePred P]:cutWeight p P≤1 := by
  unfold cutWeight
  rw [←hs]
  exact sum_le_sum fun i _=>by split_ifs <;> simp [hp]

def cutVector (b:V→ℂ) (P:V→Prop) [DecidablePred P] (i:V):ℂ:=if P i then b i else 0

theorem cutVector_overlap (b:V→ℂ) (P:V→Prop) [DecidablePred P]:
    (∑ i,conj (b i)*cutVector b P i)= (cutWeight (fun i=>Complex.normSq (b i)) P:ℂ) := by
  unfold cutWeight
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  by_cases h:P i <;> simp [cutVector,h,mul_comm (conj (b i)),Complex.mul_conj]

/-- Exact local mismatch probability: a truncated spectral vector with
retained weight r has squared norm r and overlap r with its original
normalized local state. Orthogonal projection leakage is r−r². -/
theorem cutVector_leak (b:V→ℂ) (hb:∑ i,Complex.normSq (b i)=1) (P:V→Prop) [DecidablePred P]:
    let r:=cutWeight (fun i=>Complex.normSq (b i)) P
    ∑ i,Complex.normSq (cutVector b P i-(r:ℂ)*b i)=r-r^2 := by
  let r:=cutWeight (fun i=>Complex.normSq (b i)) P
  have h (i:V):Complex.normSq (cutVector b P i-(r:ℂ)*b i)=
    (if P i then Complex.normSq (b i)*(1-2*r) else 0)+Complex.normSq (b i)*r^2 := by
    by_cases hi:P i
    · rw [cutVector,if_pos hi,show b i-(r:ℂ)*b i=(1-(r:ℂ))*b i by ring,
        Complex.normSq_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.normSq_ofReal,if_pos hi]
      ring
    · rw [cutVector,if_neg hi,zero_sub,Complex.normSq_neg,Complex.normSq_mul,Complex.normSq_ofReal,if_neg hi]
      ring
  change ∑ i,Complex.normSq (cutVector b P i-(r:ℂ)*b i)=r-r^2
  simp_rw [h,sum_add_distrib,←Finset.sum_mul,hb,one_mul]
  have he (i:V):(if P i then Complex.normSq (b i)*(1-2*r) else 0)=
      (if P i then Complex.normSq (b i) else 0)*(1-2*r):=by split_ifs <;> simp
  simp_rw [he,←Finset.sum_mul]
  change r*(1-2*r)+r^2=r-r^2
  ring

theorem threshold_leak_bound (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (lo hi t R:ℝ) (hb:∀ i,lo≤f i∧f i≤hi):
    let r:=cutWeight p (fun i=>t≤R+f i)
    r-r^2≤ (if t-hi≤R∧R<t-lo then 1 else 0) := by
  let r:=cutWeight p (fun i=>t≤R+f i)
  have hr:=cutWeight_nonneg p hp (fun i=>t≤R+f i)
  have hr1:=cutWeight_le_one p hp hs (fun i=>t≤R+f i)
  change r-r^2≤_
  by_cases h:t-hi≤R∧R<t-lo
  · rw [if_pos h]
    nlinarith [sq_nonneg r]
  · rw [if_neg h]
    by_cases h0:R<t-hi
    · have he:r=0:=by
        unfold r cutWeight
        apply sum_eq_zero
        intro i hi'
        have hn:¬t≤R+f i:=by linarith [(hb i).2]
        simp [hn]
      simp [he]
    · have hh:t-lo≤R:=by by_contra! hh; exact h ⟨le_of_not_gt h0,hh⟩
      have he:r=1:=by
        unfold r cutWeight
        have hh' (i:V):t≤R+f i:=by linarith [(hb i).1]
        simp [hh',hs]
      simp [he]

theorem local_leak_tends_zero (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (h0:∑ i,p i*f i=0) (h1:∑ i,p i*(f i)^2=1)
    (lo hi:ℝ) (hb:∀ i,lo≤f i∧f i≤hi) (a:ℕ→ℝ) (z:ℝ)
    (ha:Tendsto a atTop (𝓝 z)):
    Tendsto (fun n=>∑ w:Fin n→V,prob p w*
      (let r:=cutWeight p (fun i=>a n≤standardizedSum f n w+f i/Real.sqrt n)
       r-r^2)) atTop (𝓝 0) := by
  let lower:ℕ→ℝ:=fun n=>a n-(hi+1)/Real.sqrt n
  let upper:ℕ→ℝ:=fun n=>a n-lo/Real.sqrt n
  have hinv:Tendsto (fun n:ℕ=>(Real.sqrt n)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlo:Tendsto lower atTop (𝓝 z):=by
    have h:=ha.sub (hinv.const_mul (hi+1))
    simpa [lower,div_eq_mul_inv] using h
  have hhi:Tendsto upper atTop (𝓝 z):=by
    have h:=ha.sub (hinv.const_mul lo)
    simpa [upper,div_eq_mul_inv] using h
  have hL:=wordProb_CDF_moving p f hp hs h0 h1 lower z hlo
  have hU:=wordProb_CDF_moving p f hp hs h0 h1 upper z hhi
  have hd:=hU.sub hL
  rw [sub_self] at hd
  apply squeeze_zero' _ _ hd
  · exact Eventually.of_forall fun n=>sum_nonneg fun w _=>by
      let r:=cutWeight p (fun i=>a n≤standardizedSum f n w+f i/Real.sqrt n)
      have hr:0≤r:=cutWeight_nonneg p hp _
      have hr1:r≤1:=cutWeight_le_one p hp hs _
      change 0≤prob p w*(r-r^2)
      exact mul_nonneg (prob_nonneg p hp _) (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)])
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [←sum_sub_distrib]
    apply sum_le_sum
    intro w hw
    let R:=standardizedSum f n w
    let r:=cutWeight p (fun i=>a n≤R+f i/Real.sqrt n)
    have hN:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hscaled (i:V):lo/Real.sqrt n≤f i/Real.sqrt n∧f i/Real.sqrt n≤hi/Real.sqrt n:=
      ⟨div_le_div_of_nonneg_right (hb i).1 hN.le,div_le_div_of_nonneg_right (hb i).2 hN.le⟩
    have hleak:=threshold_leak_bound p (fun i=>f i/Real.sqrt n) hp hs _ _ (a n) R hscaled
    change r-r^2≤_ at hleak
    change prob p w*(r-r^2)≤(if R≤upper n then prob p w else 0)-(if R≤lower n then prob p w else 0)
    have hlohi:lower n≤upper n:=by
      have hbound:lo≤hi:=by
        obtain ⟨i,hi'⟩ : ∃ i,p i≠0 := by
          by_contra! h
          simp [h] at hs
        exact (hb i).1.trans (hb i).2
      unfold lower upper
      have hh:lo/Real.sqrt n≤(hi+1)/Real.sqrt n:=div_le_div_of_nonneg_right (by linarith) hN.le
      linarith
    have hweak:prob p w*(r-r^2)≤prob p w*(if a n-hi/Real.sqrt n≤R∧R<a n-lo/Real.sqrt n then 1 else 0):=
      mul_le_mul_of_nonneg_left hleak (prob_nonneg p hp _)
    apply hweak.trans
    by_cases hband:a n-hi/Real.sqrt n≤R∧R<a n-lo/Real.sqrt n
    · have hlower:lower n<R:=by
        unfold lower
        have hsmall:hi/Real.sqrt n<(hi+1)/Real.sqrt n:=div_lt_div_of_pos_right (by linarith) hN
        linarith [hband.1]
      have hupper:R≤upper n:=hband.2.le
      simp [hband,hupper,not_le_of_gt hlower]
    · rw [if_neg hband,mul_zero]
      by_cases hlow:R≤lower n
      · have hupp:R≤upper n:=hlow.trans hlohi
        simp [hlow,hupp]
      · by_cases hupp:R≤upper n <;> simp [hlow,hupp,prob_nonneg p hp]

#print axioms local_leak_tends_zero
#print axioms cutWeight_nonneg
#print axioms cutWeight_le_one
#print axioms cutVector_overlap
#print axioms cutVector_leak
#print axioms threshold_leak_bound
end FractalTimeCLT
