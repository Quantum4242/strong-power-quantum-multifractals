import FractalFiniteInfoProfile

/-! Logarithmic gap geometry for the four-variable purity profile. The
normalized error between a nonzero product gap and the sum of minima of
the two block log magnitudes is controlled only by the two relative gap
constants. Exact zero frequencies are separately counted by collision
probability; no logarithm of zero is used in the comparison. -/
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped Topology
namespace FractalFiniteInfo
set_option maxHeartbeats 1000000
open FractalCesaro FractalPurity

def logMagnitude (x:ℝ) : ℝ := -Real.log |x|

lemma minLogMagnitude (x y:ℝ) (hx:x≠0) (hy:y≠0) :
    min (logMagnitude x) (logMagnitude y) = -Real.log (max |x| |y|) := by
  unfold logMagnitude
  by_cases h:|x|≤|y|
  · rw [max_eq_right h,min_eq_right]
    linarith [Real.log_le_log (abs_pos.mpr hx) h]
  · have h':|y|≤|x| := le_of_not_ge h
    rw [max_eq_left h',min_eq_left]
    linarith [Real.log_le_log (abs_pos.mpr hy) h']

theorem gap_log_sandwich (x y c:ℝ) (hx:x≠0) (hy:y≠0) (hxy:x≠y)
    (hc:0<c) (hgap:c*max |x| |y|≤|x-y|) :
    min (logMagnitude x) (logMagnitude y)-Real.log 2 ≤ logMagnitude (x-y) ∧
      logMagnitude (x-y) ≤ min (logMagnitude x) (logMagnitude y)-Real.log c := by
  have hm:0<max |x| |y| := (abs_pos.mpr hx).trans_le (le_max_left _ _)
  have hg:0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hup:|x-y|≤2*max |x| |y| := by
    exact (abs_sub x y).trans (by linarith [le_max_left |x| |y|,le_max_right |x| |y|])
  have h1:=Real.log_le_log hg hup
  have h2:=Real.log_le_log (mul_pos hc hm) hgap
  rw [Real.log_mul (by norm_num) hm.ne'] at h1
  rw [Real.log_mul hc.ne' hm.ne'] at h2
  rw [minLogMagnitude _ _ hx hy]
  unfold logMagnitude
  exact ⟨by linarith,by linarith⟩

theorem gap_log_error (x y c:ℝ) (hx:x≠0) (hy:y≠0) (hxy:x≠y)
    (hc:0<c) (hgap:c*max |x| |y|≤|x-y|) :
    |logMagnitude (x-y)-min (logMagnitude x) (logMagnitude y)| ≤
      Real.log 2+|Real.log c| := by
  have h:=gap_log_sandwich x y c hx hy hxy hc hgap
  have hpos:=Real.log_nonneg (show 1≤(2:ℝ) by norm_num)
  exact abs_le.mpr ⟨by linarith [abs_nonneg (Real.log c)],by linarith [neg_abs_le (Real.log c)]⟩

variable {S R:Type*} [Fintype S] [Fintype R]

def qProxy (E:S→ℝ) (F:R→ℝ) (x:GapQuad S R) :=
  min (logMagnitude (E x.1.1)) (logMagnitude (E x.1.2)) +
    min (logMagnitude (F x.2.1)) (logMagnitude (F x.2.2))

theorem qGap_log_error (E:S→ℝ) (F:R→ℝ) (x:GapQuad S R) (c d:ℝ)
    (hc:0<c) (hd:0<d)
    (hE:∀ i,E i≠0) (hF:∀ i,F i≠0)
    (hgapE:∀ i j,E i≠E j→c*max |E i| |E j|≤|E i-E j|)
    (hgapF:∀ i j,F i≠F j→d*max |F i| |F j|≤|F i-F j|)
    (hzero:qGap E F x≠0) :
    |logMagnitude (qGap E F x)-qProxy E F x|≤
      2*Real.log 2+|Real.log c|+|Real.log d| := by
  have he:E x.1.1≠E x.1.2 := by
    intro h; apply hzero; simp [qGap,h]
  have hf:F x.2.1≠F x.2.2 := by
    intro h; apply hzero; simp [qGap,h]
  have hA:= gap_log_error _ _ c (hE _) (hE _) he hc (hgapE _ _ he)
  have hB:= gap_log_error _ _ d (hF _) (hF _) hf hd (hgapF _ _ hf)
  have hsum : logMagnitude (qGap E F x)-qProxy E F x =
      (logMagnitude (E x.1.1-E x.1.2)-min (logMagnitude (E x.1.1)) (logMagnitude (E x.1.2))) +
      (logMagnitude (F x.2.1-F x.2.2)-min (logMagnitude (F x.2.1)) (logMagnitude (F x.2.2))) := by
    unfold qGap qProxy logMagnitude
    rw [abs_mul,Real.log_mul (abs_ne_zero.mpr (sub_ne_zero.mpr he)) (abs_ne_zero.mpr (sub_ne_zero.mpr hf))]
    ring
  rw [hsum]
  exact (abs_add_le _ _).trans (by linarith)

def collisionProb (E:S→ℝ) (a:S→ℂ) : ℝ :=
  ∑ i,∑ j,if E i=E j then Complex.normSq (a i)*Complex.normSq (a j) else 0

lemma zero_gap_iff (E:S→ℝ) (F:R→ℝ) (x:GapQuad S R) :
    qGap E F x=0 ↔ E x.1.1=E x.1.2 ∨ F x.2.1=F x.2.2 := by
  simp [qGap,mul_eq_zero,sub_eq_zero]

/-- Exactly the collision union; equality terms remain small under the
previous spectral-rank collision asymptotic. -/
theorem zero_gap_mass (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ i,Complex.normSq (b i)=1) :
    lawMass (qMass a b) (fun x=>qGap E F x=0)=
      collisionProb E a+collisionProb F b-collisionProb E a*collisionProb F b := by
  apply Complex.ofReal_injective
  have hA : total a=1 := by unfold total weights; simp only [Complex.mul_conj,←Complex.ofReal_sum,ha,Complex.ofReal_one]
  have hB : total b=1 := by unfold total weights; simp only [Complex.mul_conj,←Complex.ofReal_sum,hb,Complex.ofReal_one]
  rw [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  have hC (G:S→ℝ) (u:S→ℂ) : (collisionProb G u:ℂ)=collisionWeight G u := by
    unfold collisionProb collisionWeight weights
    push_cast
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h:G i=G j <;> simp [h,Complex.mul_conj]
  have hD (G:R→ℝ) (u:R→ℂ) : (collisionProb G u:ℂ)=collisionWeight G u := by
    unfold collisionProb collisionWeight weights
    push_cast
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h:G i=G j <;> simp [h,Complex.mul_conj]
  rw [hC,hD,←purity_collision_value E F a b hA hB]
  unfold lawMass
  rw [Complex.ofReal_sum]
  simp only [Fintype.sum_prod_type]
  simp only [zero_gap_iff,qMass,weights,Complex.mul_conj]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  by_cases h:E i=E j ∨ F k=F l <;> simp [h,Complex.ofReal_mul]

#print axioms gap_log_sandwich
#print axioms gap_log_error
#print axioms qGap_log_error
#print axioms zero_gap_mass
end FractalFiniteInfo
