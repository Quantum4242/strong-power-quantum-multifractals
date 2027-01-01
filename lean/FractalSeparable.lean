import FractalEnergyEntropy

noncomputable section
open FractalEnergyEntropy FractalSignedLattice FractalFourierCube FractalCesaro
open FractalPhysical FractalDensitySpectrum FractalIIDMoments Finset Filter
open scoped ComplexConjugate Topology
namespace FractalSeparable
variable {V : Type*} [Fintype V] {r m n : ℕ} [NeZero m]

lemma unit_char (g v : Torus r m) : Complex.normSq (signedChar g v) = 1 := by
  apply Complex.ofReal_injective
  rw [←Complex.mul_conj,signedChar_conj,←signedChar_add,add_neg_cancel,signedChar_zero,
    Complex.ofReal_one]

def localVector (b : V → ℂ) (a : V → Label r) (g : Torus r m) (i : V) : ℂ :=
  b i * signedChar g (reduce (a i))

omit [Fintype V] in
lemma product_vector (b : V → ℂ) (a : V → Label r) (g : Torus r m) (u : Fin n → V) :
    wordAmp (localVector b a g) u = wordAmp b u * signedChar g (reduce (labelSum a u)) := by
  simp only [wordAmp,localVector,prod_mul_distrib,labelSum,reduce_sum,signedChar_sum]

omit [Fintype V] in
lemma character_average (b : V → ℂ) (a : V → Label r) (u v : Fin n → V)
    (hd : ∀ j, ((labelSum a v).2 j - (labelSum a u).2 j).natAbs < m) :
    (∑ g : Torus r m, wordAmp (localVector b a g) u * conj (wordAmp (localVector b a g) v)) /
      (Fintype.card (Torus r m) : ℂ) =
    if labelSum a u = labelSum a v then wordAmp b u * conj (wordAmp b v) else 0 := by
  have hh (g : Torus r m) :
      wordAmp (localVector b a g) u * conj (wordAmp (localVector b a g) v) =
        (wordAmp b u * conj (wordAmp b v)) *
          signedChar g (reduce (labelSum a u) + -reduce (labelSum a v)) := by
    rw [product_vector,product_vector,map_mul,signedChar_conj,mul_mul_mul_comm,←signedChar_add]
  have hcard : (Fintype.card (Torus r m) : ℂ) = 2*(m:ℂ)^r := by
    simp [Torus,FractalLatticeMoment.Grid,ZMod.card]
  have hc : (Fintype.card (Torus r m) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [hh,←mul_sum,signedChar_orthogonal]
  have he : reduce (m:=m) (labelSum a u) + -reduce (labelSum a v) = 0 ↔
      labelSum a u = labelSum a v := by
    rw [←sub_eq_add_neg,sub_eq_zero,reduce_no_alias _ _ hd]
  simp only [he,←hcard]
  split
  · exact mul_div_cancel_right₀ _ hc
  · rw [mul_zero,zero_div]

lemma word_match (E : V → ℝ) (b : V → ℂ) (a : V → Label r)
    (f : Multiplicative (Label r) →* ℝ) (hf : Function.Injective f)
    (c : ℝ) (hc : c ≠ 0) (ha : ∀ i, law b i ≠ 0 → E i = c*f (Multiplicative.ofAdd (a i)))
    (u v : Fin n → V) :
    (if energy E u = energy E v then wordAmp b u * conj (wordAmp b v) else 0) =
    (if labelSum a u = labelSum a v then wordAmp b u * conj (wordAmp b v) else 0) := by
  have hprod (w : Fin n → V) (hw : wordAmp b w ≠ 0) :
      energy E w = c^n * f (Multiplicative.ofAdd (labelSum a w)) := by
    rw [signed_product_word f a w,← show (∏ _ : Fin n,c) = c^n by simp,←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    exact ha _ (fun h => prod_ne_zero_iff.mp hw i hi (Complex.normSq_eq_zero.mp h))
  by_cases hu : wordAmp b u = 0
  · simp [hu]
  by_cases hv : wordAmp b v = 0
  · simp [hv]
  simp only [hprod u hu,hprod v hv,mul_right_inj' (pow_ne_zero _ hc),
    hf.eq_iff,Multiplicative.ofAdd.injective.eq_iff]

/-- A single finite ensemble works simultaneously for all entries.
Every component is an n-fold tensor power of one normalized vector. -/
theorem separable_cesaro [DecidableEq V] (E : V → ℝ) (b : V → ℂ)
    (hb : ∑ i, law b i = 1) (hn : ∀ i, law b i ≠ 0 → E i ≠ 0) (n : ℕ) :
    ∃ (N : ℕ) (_ : 0 < N) (ψ : Fin N → V → ℂ),
      (∀ g, ∑ i, Complex.normSq (ψ g i) = 1) ∧
      ∀ u v : Fin n → V,
      Tendsto (fun T : ℝ => avg (fun t => (wordAmp b u * phase (energy E u) t) *
        conj (wordAmp b v * phase (energy E v) t)) T) atTop
        (𝓝 ((∑ g, wordAmp (ψ g) u * conj (wordAmp (ψ g) v)) / (N:ℂ))) := by
  obtain ⟨r,a,L,j,hj,_,hl,_,ha⟩ := log_basis (law b) E (fun _ => Complex.normSq_nonneg _) hb hn
  let D := fun z : (Fin n → V) × (Fin n → V) × Fin r =>
    ((labelSum a z.2.1).2 z.2.2 - (labelSum a z.1).2 z.2.2).natAbs
  obtain ⟨d,hd⟩ := (Set.finite_range D).bddAbove
  let G := Torus r (d+1)
  let e := (Fintype.equivFin G).symm
  refine ⟨Fintype.card G,Fintype.card_pos,fun i => localVector b a (e i),?_,?_⟩
  · intro g
    simp only [localVector,map_mul,unit_char,mul_one]
    exact hb
  intro u v
  have hbound (k : Fin r) : ((labelSum a v).2 k - (labelSum a u).2 k).natAbs < d+1 :=
    Nat.lt_succ_of_le (hd (Set.mem_range_self (f:=D) (u,v,k)))
  rw [e.sum_comp (fun g : G => wordAmp (localVector b a g) u * conj (wordAmp (localVector b a g) v)),
    character_average b a u v hbound,
    ←word_match E b a _ (decode_injective L hl) _ (hn j hj.ne') ha]
  exact density_cesaro (energy E) (wordAmp b) u v

#print axioms unit_char
#print axioms product_vector
#print axioms character_average
#print axioms word_match
#print axioms separable_cesaro
end FractalSeparable
