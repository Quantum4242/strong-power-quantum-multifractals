import FractalFiniteInfoEntropyLogBins

noncomputable section
open Classical Finset
open scoped BigOperators
namespace FractalFiniteInfoEntropy
variable {S R:Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

lemma localBin_good_of_slow (l w s m:ℝ) {k:ℕ} (r:Fin (k+2)) (x:ℝ)
    (h:localBinClass l w s m r x=0) : binGood r := by
  by_contra hh
  simp [localBinClass,hh] at h

lemma localBin_good_of_fast (l w s m:ℝ) {k:ℕ} (r:Fin (k+2)) (x:ℝ)
    (h:localBinClass l w s m r x=1) : binGood r := by
  by_contra hh
  simp [localBinClass,hh] at h

lemma logBin_pair_slow (l w s m:ℝ) (k:ℕ) (hw:0<w) (x y:ℝ)
    (h:localBinClass l w s m (logBin l w k hw y) x=0) : x+y+s≤ -m := by
  exact localBin_slow l w s m _ _ _ (logBin_good_bounds l w k hw y (localBin_good_of_slow l w s m _ _ h)).2.le h

lemma logBin_pair_fast (l w s m:ℝ) (k:ℕ) (hw:0<w) (x y:ℝ)
    (h:localBinClass l w s m (logBin l w k hw y) x=1) : m≤x+y+s := by
  exact localBin_fast l w s m _ _ _ (logBin_good_bounds l w k hw y (localBin_good_of_fast l w s m _ _ h)).1 h

lemma logBin_pair_shell (l w s m:ℝ) (k:ℕ) (hw:0<w) (x y:ℝ)
    (h:localBinClass l w s m (logBin l w k hw y) x=2) :
    (y<l ∨ l+k*w≤y) ∨ |x+y+s|<m+w := by
  by_cases hh:binGood (logBin l w k hw y)
  · right
    obtain ⟨hl,hu⟩:=logBin_good_bounds l w k hw y hh
    obtain ⟨h1,h2⟩:=localBin_shell l w s m _ _ _ hh hl hu.le h
    exact abs_lt.mpr ⟨h1,h2⟩
  · exact Or.inl (logBin_bad_tail l w k hw y hh)

/-- The actual weighted shell of log bins is bounded by a single
joint-log strip and the opposite-coordinate tail probabilities. -/
theorem logBin_shell_mass_bound (a:S→ℂ) (b:R→ℂ) (X:S→ℝ) (Y:R→ℝ)
    (l w s m:ℝ) (k:ℕ) (hw:0<w)
    (ha:∑ i,Complex.normSq (a i)=1) :
    leftShellMass a b (logBin l w k hw∘Y) (fun r i=>localBinClass l w s m r (X i)) ≤
      (∑ j,if Y j<l∨l+k*w≤Y j then Complex.normSq (b j) else 0)+
      (∑ i,∑ j,if |X i+Y j+s|<m+w then Complex.normSq (a i)*Complex.normSq (b j) else 0) := by
  rw [leftShellMass_pair]
  have ht : (∑ j,if Y j<l∨l+k*w≤Y j then Complex.normSq (b j) else 0)=
      ∑ i,∑ j,if Y j<l∨l+k*w≤Y j then Complex.normSq (a i)*Complex.normSq (b j) else 0 := by
    have hh (i:S) (j:R) :
        (if Y j<l∨l+k*w≤Y j then Complex.normSq (a i)*Complex.normSq (b j) else 0)=
        Complex.normSq (a i)*(if Y j<l∨l+k*w≤Y j then Complex.normSq (b j) else 0):=by
      split_ifs <;> simp
    simp_rw [hh,←Finset.mul_sum,←Finset.sum_mul,ha,one_mul]
  rw [ht,←Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←Finset.sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hn:0≤Complex.normSq (a i)*Complex.normSq (b j):=mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  by_cases h:localBinClass l w s m (logBin l w k hw (Y j)) (X i)=2
  · have hh:=logBin_pair_shell l w s m k hw (X i) (Y j) h
    rcases hh with htail|hstrip
    · simp [h,htail]
      split_ifs <;> linarith
    · simp [h,hstrip]
      split_ifs <;> linarith
  · simp [h]
    positivity

#print axioms logBin_pair_slow
#print axioms logBin_pair_fast
#print axioms logBin_pair_shell
#print axioms logBin_shell_mass_bound
end FractalFiniteInfoEntropy
