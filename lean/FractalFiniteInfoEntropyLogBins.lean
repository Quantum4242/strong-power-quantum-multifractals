import FractalFiniteInfoEntropyTailBins

noncomputable section
open Classical Finset
open scoped BigOperators
namespace FractalFiniteInfoEntropy

/-- Opposite-coordinate log bins: lower tail (0), k uniform bins, upper tail (k+1). -/
def logBin (l w:ℝ) (k:ℕ) (hw:0<w) (y:ℝ) : Fin (k+2) :=
  if h₀:y<l then 0 else if h₁:l+k*w≤y then ⟨k+1,by omega⟩
  else ⟨⌊(y-l)/w⌋₊+1,by
    have hk : (y-l)/w<k:= (div_lt_iff₀ hw).2 (by push_cast; linarith)
    have hn : ⌊(y-l)/w⌋₊<k:=(Nat.floor_lt (div_nonneg (sub_nonneg.mpr (le_of_not_gt h₀)) hw.le)).2 hk -- replace
    omega⟩

def binGood {k:ℕ} (r:Fin (k+2)) : Prop := 0<r.val ∧ r.val≤k

def binLo (l w:ℝ) {k:ℕ} (r:Fin (k+2)) : ℝ := l+(r.val-1:ℕ)*w

def binHi (l w:ℝ) {k:ℕ} (r:Fin (k+2)) : ℝ := binLo l w r+w

lemma logBin_good_bounds (l w:ℝ) (k:ℕ) (hw:0<w) (y:ℝ)
    (h:binGood (logBin l w k hw y)) :
    binLo l w (logBin l w k hw y)≤y ∧ y<binHi l w (logBin l w k hw y) := by
  unfold logBin at *
  split_ifs at h ⊢ with h0 h1
  · simp [binGood] at h
  · simp [binGood] at h
  · have hz : 0≤(y-l)/w:=div_nonneg (sub_nonneg.mpr (le_of_not_gt h0)) hw.le
    have hl:=Nat.floor_le hz
    have hu:=Nat.lt_floor_add_one ((y-l)/w)
    simp only [binLo,binHi,Fin.val_mk,Nat.add_sub_cancel] 
    constructor
    · have hh := (le_div_iff₀ hw).mp hl
      linarith
    · have hh := (div_lt_iff₀ hw).mp hu
      linarith

lemma logBin_bad_tail (l w:ℝ) (k:ℕ) (hw:0<w) (y:ℝ)
    (h:¬binGood (logBin l w k hw y)) :
    y<l ∨ l+k*w≤y := by
  unfold logBin at h
  split_ifs at h with h0 h1
  · exact Or.inl h0
  · exact Or.inr h1
  · exfalso
    apply h
    unfold binGood
    have hk : (y-l)/w<k:= (div_lt_iff₀ hw).2 (by push_cast; linarith)
    have hn : ⌊(y-l)/w⌋₊<k:=(Nat.floor_lt (div_nonneg (sub_nonneg.mpr (le_of_not_gt h0)) hw.le)).2 hk
    simp only [Fin.val_mk]
    omega

def localBinClass (l w s margin:ℝ) {k:ℕ} (r:Fin (k+2)) (x:ℝ) : Fin 3 :=
  if ¬binGood r then 2 else if x+binHi l w r+s≤ -margin then 0
  else if margin≤x+binLo l w r+s then 1 else 2

lemma localBin_slow (l w s margin:ℝ) {k:ℕ} (r:Fin (k+2)) (x y:ℝ)
    (hy:y≤binHi l w r) (h:localBinClass l w s margin r x=0) :
    x+y+s≤ -margin := by
  unfold localBinClass at h
  split_ifs at h <;> try contradiction
  linarith

lemma localBin_fast (l w s margin:ℝ) {k:ℕ} (r:Fin (k+2)) (x y:ℝ)
    (hy:binLo l w r≤y) (h:localBinClass l w s margin r x=1) :
    margin≤x+y+s := by
  unfold localBinClass at h
  split_ifs at h <;> try contradiction
  linarith

lemma localBin_shell (l w s margin:ℝ) {k:ℕ} (r:Fin (k+2)) (x y:ℝ)
    (hg:binGood r) (hlo:binLo l w r≤y) (hhi:y≤binHi l w r)
    (h:localBinClass l w s margin r x=2) :
    -(margin+w)<x+y+s ∧ x+y+s<margin+w := by
  unfold localBinClass at h
  split_ifs at h <;> try contradiction
  unfold binHi at *
  constructor <;> linarith

#print axioms logBin_good_bounds
#print axioms logBin_bad_tail
#print axioms localBin_slow
#print axioms localBin_fast
#print axioms localBin_shell
end FractalFiniteInfoEntropy
