import FractalFiniteInfoRenyiShannonSqueeze
import FractalFiniteInfoEntropyCriticalLimit
import FractalFiniteInfoEntropyBinOccupancy
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo

def rectangleFast (l w z m:ℝ) {k:ℕ} (r:Fin (k+2)×Fin (k+2)):Prop :=
  binGood r.1 ∧ binGood r.2 ∧ m≤binLo l w r.1+binLo l w r.2+z
def rectangleSlow (l w z m:ℝ) {k:ℕ} (r:Fin (k+2)×Fin (k+2)):Prop :=
  binGood r.1 ∧ binGood r.2 ∧ binHi l w r.1+binHi l w r.2+z≤ -m

lemma rectangleFast_physical (l w z m:ℝ) (k:ℕ) (hw:0<w) (x y:ℝ)
    (h:rectangleFast l w z m (logBin l w k hw y,logBin l w k hw x)):
    m≤x+y+z:=by
  have hx:=logBin_good_bounds l w k hw x h.2.1
  have hy:=logBin_good_bounds l w k hw y h.1
  linarith [h.2.2]
lemma rectangleSlow_physical (l w z m:ℝ) (k:ℕ) (hw:0<w) (x y:ℝ)
    (h:rectangleSlow l w z m (logBin l w k hw y,logBin l w k hw x)):
    x+y+z≤ -m:=by
  have hx:=logBin_good_bounds l w k hw x h.2.1
  have hy:=logBin_good_bounds l w k hw y h.1
  linarith [h.2.2]

lemma rectangle_unresolved (l w z m:ℝ) (k:ℕ) (hw:0<w) (x y:ℝ)
    (hF:¬rectangleFast l w z m (logBin l w k hw y,logBin l w k hw x))
    (hS:¬rectangleSlow l w z m (logBin l w k hw y,logBin l w k hw x)):
    (x<l∨l+k*w≤x)∨(y<l∨l+k*w≤y)∨ |x+y+z|<m+2*w:=by
  by_cases hx:binGood (logBin l w k hw x)
  · by_cases hy:binGood (logBin l w k hw y)
    · right; right
      have hF':binLo l w (logBin l w k hw y)+binLo l w (logBin l w k hw x)+z<m:=by
        by_contra! hh; exact hF ⟨hy,hx,hh⟩
      have hS': -m<binHi l w (logBin l w k hw y)+binHi l w (logBin l w k hw x)+z:=by
        by_contra! hh; exact hS ⟨hy,hx,hh⟩
      obtain ⟨hx0,hx1⟩:=logBin_good_bounds l w k hw x hx
      obtain ⟨hy0,hy1⟩:=logBin_good_bounds l w k hw y hy
      rw [abs_lt]
      unfold binHi at *
      constructor <;> linarith
    · exact Or.inr (Or.inl (logBin_bad_tail l w k hw y hy))
  · exact Or.inl (logBin_bad_tail l w k hw x hx)

variable {S R I J:Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype R] [DecidableEq R] [Nonempty R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma rectangleMass_pair (a:S→ℂ) (b:R→ℂ) (f:S→I) (g:R→J) (P:J×I→Prop) [DecidablePred P]:
    rectangleMass a b f g P=pairProb a b (fun i j=>P (g j,f i)):=by
  unfold rectangleMass rectangleWeight pairProb partMass
  rw [Fintype.sum_prod_type]
  have h (r:J) (s:I):
      (if P (r,s) then (∑ i,if f i=s then Complex.normSq (a i) else 0)*
        (∑ j,if g j=r then Complex.normSq (b j) else 0) else 0)=
      ∑ i,∑ j,if f i=s ∧ g j=r ∧ P (r,s) then Complex.normSq (a i)*Complex.normSq (b j) else 0:=by
    split_ifs with hp
    · simp_rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases hf:f i=s <;> by_cases hg:g j=r <;> simp [hf,hg,hp]
    · simp [hp]
  simp_rw [h]
  let G:=fun (r:J) (s:I) (i:S) (j:R)=>if f i=s ∧ g j=r ∧ P (r,s) then Complex.normSq (a i)*Complex.normSq (b j) else 0
  change (∑ r,∑ s,∑ i,∑ j,G r s i j)=_
  have hswap:(∑ r,∑ s,∑ i,∑ j,G r s i j)=(∑ i,∑ j,∑ r,∑ s,G r s i j):=by
    calc
      _=∑ r,∑ i,∑ s,∑ j,G r s i j:=by
        apply sum_congr rfl; intro r _
        exact sum_comm
      _=∑ i,∑ r,∑ s,∑ j,G r s i j:=sum_comm
      _=∑ i,∑ r,∑ j,∑ s,G r s i j:=by
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro r _
        exact sum_comm
      _=_:=by
        apply sum_congr rfl; intro i _
        exact sum_comm
  rw [hswap]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (g j)]
  · rw [Finset.sum_eq_single (f i)]
    · simp [G]
    · intro s _ hs
      simp [G,Ne.symm hs]
    · simp
  · intro r _ hr
    simp [G,Ne.symm hr]
  · simp

/-- Error in counting a fast or slow event by complete log rectangles
is bounded by both marginal tails and the joint boundary strip. -/
theorem rectangle_mass_approx (a:S→ℂ) (b:R→ℂ) (X:S→ℝ) (Y:R→ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (l w z m:ℝ) (k:ℕ) (hw:0<w) (hm:0<m):
    let f:=logBin l w k hw∘X
    let g:=logBin l w k hw∘Y
    let err:=(∑ i,if X i<l∨l+k*w≤X i then Complex.normSq (a i) else 0)+
      (∑ j,if Y j<l∨l+k*w≤Y j then Complex.normSq (b j) else 0)+
      pairProb a b (fun i j=>|X i+Y j+z|<m+2*w)
    pairProb a b (fun i j=>0<X i+Y j+z)-err≤rectangleMass a b f g (rectangleFast l w z m) ∧
      1-pairProb a b (fun i j=>0<X i+Y j+z)-err≤rectangleMass a b f g (rectangleSlow l w z m):=by
  dsimp only
  rw [rectangleMass_pair,rectangleMass_pair]
  let P:=fun i j=>0<X i+Y j+z
  let F:=fun i j=>rectangleFast l w z m (logBin l w k hw (Y j),logBin l w k hw (X i))
  let Q:=fun i j=>rectangleSlow l w z m (logBin l w k hw (Y j),logBin l w k hw (X i))
  let A:=fun i=>X i<l∨l+k*w≤X i
  let B:=fun j=>Y j<l∨l+k*w≤Y j
  let C:=fun i j=>|X i+Y j+z|<m+2*w
  have hA:(∑ i,if A i then Complex.normSq (a i) else 0)=pairProb a b (fun i _=>A i):=by
    unfold pairProb
    apply sum_congr rfl
    intro i _
    split_ifs with h
    · rw [←mul_sum,hb,mul_one]
    · simp [h]
  have hB:(∑ j,if B j then Complex.normSq (b j) else 0)=pairProb a b (fun _ j=>B j):=by
    unfold pairProb
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    split_ifs with h
    · rw [←sum_mul,ha,one_mul]
    · simp [h]
  have hcomp:pairProb a b (fun i j=>¬P i j)=1-pairProb a b P:=by
    have he:pairProb a b (fun i j=>¬P i j)+pairProb a b P=1:=by
      unfold pairProb
      rw [←sum_add_distrib]
      simp_rw [←sum_add_distrib]
      calc
        _=∑ i,∑ j,Complex.normSq (a i)*Complex.normSq (b j):=by
          apply sum_congr rfl; intro i _
          apply sum_congr rfl; intro j _
          by_cases hh:P i j <;> simp [hh]
        _=_:=by simp_rw [←mul_sum,hb,mul_one,ha]
    linarith
  have hfast:pairProb a b P≤pairProb a b F+pairProb a b (fun i _=>A i)+pairProb a b (fun _ j=>B j)+pairProb a b C:=by
    unfold pairProb
    simp_rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have hn:=mul_nonneg (Complex.normSq_nonneg (a i)) (Complex.normSq_nonneg (b j))
    by_cases hp:P i j
    · by_cases hf:F i j
      · simp [hp,hf]; split_ifs <;> linarith
      · have hq:¬Q i j:=fun h=>by have hh:=rectangleSlow_physical l w z m k hw _ _ h; dsimp [P] at hp; linarith
        have hh:=rectangle_unresolved l w z m k hw (X i) (Y j) hf hq
        change A i∨B j∨C i j at hh
        rcases hh with hhA|hhB|hhC
        · simp [hp,hf,hhA]; split_ifs <;> linarith
        · simp [hp,hf,hhB]; split_ifs <;> linarith
        · simp [hp,hf,hhC]; split_ifs <;> linarith
    · simp [hp]; split_ifs <;> linarith
  have hslow:pairProb a b (fun i j=>¬P i j)≤pairProb a b Q+pairProb a b (fun i _=>A i)+pairProb a b (fun _ j=>B j)+pairProb a b C:=by
    unfold pairProb
    simp_rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have hn:=mul_nonneg (Complex.normSq_nonneg (a i)) (Complex.normSq_nonneg (b j))
    by_cases hp:P i j
    · simp [hp]; split_ifs <;> linarith
    · by_cases hq:Q i j
      · simp [hp,hq]; split_ifs <;> linarith
      · have hf:¬F i j:=fun h=>by have hh:=rectangleFast_physical l w z m k hw _ _ h; apply hp; dsimp [P]; linarith
        have hh:=rectangle_unresolved l w z m k hw (X i) (Y j) hf hq
        change A i∨B j∨C i j at hh
        rcases hh with hhA|hhB|hhC
        · simp [hp,hq,hhA]; split_ifs <;> linarith
        · simp [hp,hq,hhB]; split_ifs <;> linarith
        · simp [hp,hq,hhC]; split_ifs <;> linarith
  rw [hcomp] at hslow
  change pairProb a b P-((∑ i,if A i then Complex.normSq (a i) else 0)+
    (∑ j,if B j then Complex.normSq (b j) else 0)+pairProb a b C)≤pairProb a b F ∧
    1-pairProb a b P-((∑ i,if A i then Complex.normSq (a i) else 0)+
    (∑ j,if B j then Complex.normSq (b j) else 0)+pairProb a b C)≤pairProb a b Q
  rw [hA,hB]
  exact ⟨by linarith,by linarith⟩
#print axioms rectangleMass_pair
#print axioms rectangle_mass_approx
end FractalFiniteInfoEntropy
