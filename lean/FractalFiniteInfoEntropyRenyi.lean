import FractalFiniteInfoEntropyGram

noncomputable section
open Classical Finset
open scoped Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

lemma moment_pos (p:S→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (α:ℝ) :
    0<moment p α := by
  have hn : ∃ i,0<p i := by
    by_contra! h
    have he : ∀ i,p i=0 := fun i=>le_antisymm (h i) (hp i)
    simp [he] at hs
  obtain ⟨i,hi⟩:=hn
  exact (Real.rpow_pos_of_pos hi _).trans_le
    (Finset.single_le_sum (f:=fun j=>p j^α) (fun j _=>Real.rpow_nonneg (hp j) _) (mem_univ i))

theorem diagonal_renyi (A:Matrix S S ℂ) (h:A.IsHermitian)
    (hp:∀ j,0≤h.eigenvalues j) (ht:A.trace=1)
    (α:ℝ) (hα:0<α) (hne:α≠1) :
    renyi h.eigenvalues α≤renyi (fun i=>(A i i).re) α := by
  have hd : ∀ i,0≤(A i i).re := by
    intro i
    rw [diagonal_mixture A h i]
    exact Finset.sum_nonneg fun j _=>mul_nonneg (diagLaw_nonneg A h i j) (hp j)
  have hs : ∑ i,(A i i).re=1:=by
    apply_fun Complex.re at ht
    simpa [Matrix.trace,Matrix.diag,Complex.re_sum] using ht
  have hsp := eigenvalues_sum_one A h ht
  have h₁ := moment_pos _ hp hsp α
  have h₂ := moment_pos _ hd hs α
  unfold renyi
  rcases lt_or_gt_of_ne hne with ha|ha
  · apply div_le_div_of_nonneg_right _ (by linarith)
    exact Real.log_le_log h₁ (diagonal_moment_low A h hp α hα.le ha.le)
  · rw [show 1-α=-(α-1) by ring,div_neg,div_neg,neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (Real.log_le_log h₂ (diagonal_moment_high A h hp α ha.le)) (by linarith)

theorem renyi_upper_from_atom (p:S→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (α:ℝ) (hα:1<α) (i:S) (hi:0<p i) :
    renyi p α ≤ α/(α-1)*(-Real.log (p i)) := by
  have hb : (p i)^α≤moment p α :=
    Finset.single_le_sum (f:=fun j=>p j^α) (fun j _=>Real.rpow_nonneg (hp j) _) (mem_univ i)
  have hh:=Real.log_le_log (Real.rpow_pos_of_pos hi _) hb
  rw [Real.log_rpow hi] at hh
  unfold renyi
  have he : 1-α=-(α-1):=by ring
  rw [he,div_neg]
  rw [←neg_div]
  apply (div_le_iff₀ (sub_pos.mpr hα)).2
  field_simp
  nlinarith

lemma atom_ge_second_moment (p:S→ℝ) (hp:∀ i,0≤p i)
    (hs:∑ i,p i=1) : ∃ i,∑ j,p j^2≤p i := by
  have hn : (univ:Finset S).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hs
    norm_num at hs
  obtain ⟨i,hi,hm⟩:=Finset.exists_max_image univ p hn
  refine ⟨i,?_⟩
  calc
    ∑ j,p j^2≤∑ j,p j*p i:=Finset.sum_le_sum fun j hj=>by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (hm j hj) (hp j)
    _=p i:=by rw [←Finset.sum_mul,hs,one_mul]

theorem renyi_upper_from_second_moment (p:S→ℝ) (hp:∀ i,0≤p i)
    (hs:∑ i,p i=1) (α:ℝ) (hα:1<α) :
    renyi p α ≤ α/(α-1)*(-Real.log (∑ j,p j^2)) := by
  obtain ⟨i,hi⟩:=atom_ge_second_moment p hp hs
  have hm:=moment_pos p hp hs 2
  have hpos : 0<∑ i,p i^2 := by
    simpa [moment,Real.rpow_natCast] using hm
  have h := renyi_upper_from_atom p hp hs α hα i (hpos.trans_le hi)
  exact h.trans (mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hpos hi))
    (div_nonneg (by linarith) (by linarith)))

theorem actual_renyi_bounds (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hα:1<α) :
    renyi (reduced_hermitian E F a b t).eigenvalues α ≤
      α/(α-1)*(-Real.log (FractalPurity.purity E F a b t).re) ∧
    renyi (reduced_hermitian E F a b t).eigenvalues α ≤
      renyi (fun i=>Complex.normSq (a i)) α := by
  let A:=FractalPurity.reduced E F a b t
  let h:=reduced_hermitian E F a b t
  have hp : ∀ j,0≤h.eigenvalues j :=
    Matrix.eigenvalues_self_mul_conjTranspose_nonneg _
  have ht : A.trace=1 := by
    unfold A Matrix.trace Matrix.diag
    simp_rw [reduced_diagonal E F a b t hb]
    rw [←Complex.ofReal_sum,ha,Complex.ofReal_one]
  have he := eigenvalues_sum_one A h ht
  refine ⟨?_,?_⟩
  · have hh := trace_square A h
    rw [trace_square_purity A h] at hh
    change FractalPurity.purity E F a b t= _ at hh
    apply_fun Complex.re at hh
    simp only [Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re] at hh
    rw [hh]
    exact renyi_upper_from_second_moment _ hp he α hα
  · have hh := diagonal_renyi A h hp ht α (by linarith) (by linarith)
    simpa only [A,reduced_diagonal E F a b t hb,Complex.ofReal_re] using hh

#print axioms atom_ge_second_moment
#print axioms renyi_upper_from_second_moment
#print axioms actual_renyi_bounds
#print axioms diagonal_renyi
#print axioms renyi_upper_from_atom
end FractalFiniteInfoEntropy
