import FractalSwitchRelativeLimit

/-! Polynomial control of a one-coordinate change. The proof uses a
coefficient recurrence instead of the arcsine integration by parts,
and gives an O(n²) ratio, sufficient for every local exponent. -/
noncomputable section
open Classical Finset Polynomial Filter
open scoped Topology
set_option maxHeartbeats 500000
namespace FractalSwitch

def oneFactor (r a:ℝ) (p:Polynomial ℝ) := (C r+C a*X)*p

lemma oneFactor_zero (r a:ℝ) (p:Polynomial ℝ) :
    (oneFactor r a p).coeff 0=r*p.coeff 0 := by
  unfold oneFactor
  rw [Polynomial.mul_coeff_zero,coeff_add,Polynomial.mul_coeff_zero]
  simp

lemma oneFactor_succ (r a:ℝ) (p:Polynomial ℝ) (j:ℕ) :
    (oneFactor r a p).coeff (j+1)=r*p.coeff (j+1)+a*p.coeff j := by
  unfold oneFactor
  rw [add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_C_mul,coeff_X_mul]

lemma factor_recover (r a:ℝ) (p:Polynomial ℝ) (hr:1/4≤|r|) (ha:|a|≤|r|) (j:ℕ) :
    |p.coeff j|≤4*∑ l∈range (j+1),|(oneFactor r a p).coeff l| := by
  induction j with
  | zero =>
    simp only [Nat.zero_add,range_one,sum_singleton,oneFactor_zero,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hr (abs_nonneg (p.coeff 0))]
  | succ j ih =>
    let g:=oneFactor r a p
    have hg : r*p.coeff (j+1)=g.coeff (j+1)-a*p.coeff j := by dsimp [g]; rw [oneFactor_succ]; ring
    have hh : |r| *|p.coeff (j+1)|≤|g.coeff (j+1)| +|a| *|p.coeff j| := by
      rw [←abs_mul,hg,←abs_mul]
      exact abs_sub _ _
    have hr0 : 0 < |r| := by linarith
    have ht : |p.coeff (j+1)| ≤ (4:ℝ)*|g.coeff (j+1)| +|p.coeff j| := by
      have hb : |r| *|p.coeff (j+1)| ≤ |g.coeff (j+1)| +|r| *|p.coeff j| :=
        hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (abs_nonneg _)))
      have hc : |g.coeff (j+1)|≤|r| *(4*|g.coeff (j+1)|) := by
        nlinarith [mul_le_mul_of_nonneg_right hr (abs_nonneg (g.coeff (j+1)))]
      apply le_of_mul_le_mul_left _ hr0
      calc
        _≤|g.coeff (j+1)| +|r| *|p.coeff j| := hb
        _≤|r| *(4*|g.coeff (j+1)|)+|r| *|p.coeff j| := add_le_add hc le_rfl
        _=_ := by ring
    rw [Finset.sum_range_succ]
    change _≤4*((∑ l∈range (j+1),|g.coeff l|)+|g.coeff (j+1)|)
    linarith

theorem factor_change (r r' a:ℝ) (p:Polynomial ℝ) (hr:1/4≤|r|)
    (ha:|a|≤|r|) (hsize:|r'| +|a|≤1) (n:ℕ) :
    coeffMass (oneFactor r' a p) n ≤ 16*((n:ℝ)+1)^2*coeffMass (oneFactor r a p) n := by
  let g:=oneFactor r a p
  let B:=∑ l∈range (n+1),|g.coeff l|
  have hB:0≤B := sum_nonneg fun _ _=>abs_nonneg _
  have h (j:ℕ) (hj:j≤n): |p.coeff j|≤4*B := by
    apply (factor_recover r a p hr ha j).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun l _ _=>abs_nonneg _)
  have hc (j:ℕ) (hj:j≤n): |(oneFactor r' a p).coeff j|≤4*B := by
    cases j with
    | zero =>
      rw [oneFactor_zero,abs_mul]
      have hp:=h 0 (by omega)
      calc
        _≤|r'| *(4*B) := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _≤1*(4*B) := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a]) (by positivity)
        _=_ := by ring
    | succ j =>
      rw [oneFactor_succ]
      calc
        _≤|r'*p.coeff (j+1)| +|a*p.coeff j| := abs_add_le _ _
        _=|r'| *|p.coeff (j+1)| +|a| *|p.coeff j| := by rw [abs_mul,abs_mul]
        _≤|r'| *(4*B)+|a| *(4*B) :=
          add_le_add (mul_le_mul_of_nonneg_left (h _ hj) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (h j (by omega)) (abs_nonneg _))
        _≤1*(4*B) := by rw [←add_mul]; exact mul_le_mul_of_nonneg_right hsize (by positivity)
        _=_:=by ring
  have hCS : B^2≤((n:ℝ)+1)*coeffMass g n := by
    have hq:=sum_mul_sq_le_sq_mul_sq (range (n+1)) (fun j=> (1:ℝ)) (fun j=>|g.coeff j|)
    simpa [B,coeffMass,Nat.cast_succ,sq_abs] using hq
  unfold coeffMass
  calc
    _≤∑ j∈range (n+1),(4*B)^2:=sum_le_sum fun j hj=>by
      have h' :=hc j (by have := mem_range.mp hj; omega)
      rw [←sq_abs ((oneFactor r' a p).coeff j)]
      exact pow_le_pow_left₀ (abs_nonneg _) h' 2
    _=((n:ℝ)+1)*16*B^2 :=by simp; ring
    _≤((n:ℝ)+1)*16*(((n:ℝ)+1)*coeffMass g n) :=
      mul_le_mul_of_nonneg_left hCS (by positivity)
    _=_ :=by unfold g coeffMass; ring

section Slots
variable {K:Type*} [Fintype K]

lemma linPoly_change (r r' a:K→ℝ) (i:K) (he:∀ j, j≠i → r' j=r j)
    (hr:1/4≤|r i|) (ha:|a i|≤|r i|) (hsize:|r' i| + |a i|≤1) :
    coeffMass (linPoly r' a) (Fintype.card K) ≤
      16*((Fintype.card K:ℝ)+1)^2*coeffMass (linPoly r a) (Fintype.card K) := by
  let p := ∏ j∈(univ:Finset K).erase i, (C (r j)+C (a j)*X)
  have hp:linPoly r a=oneFactor (r i) (a i) p := by
    unfold linPoly oneFactor p
    exact (mul_prod_erase univ _ (mem_univ i)).symm
  have hp':linPoly r' a=oneFactor (r' i) (a i) p := by
    unfold linPoly oneFactor p
    rw [←mul_prod_erase univ (fun j=>C (r' j)+C (a j)*X) (mem_univ i)]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [he j (ne_of_mem_erase hj)]
  rw [hp,hp']
  exact factor_change _ _ _ _ hr ha hsize _

lemma coeffMass_slot (b b':K→Fin 4→ℝ) (i:K)
    (h0:∀ j,b' j 0=b j 0)
    (he:∀ j, j≠i → b' j=b j)
    (hr:1/4≤|b i 1+b i 2+b i 3|)
    (ha:|b i 0|≤|b i 1+b i 2+b i 3|)
    (hsize:|b' i 1+b' i 2+b' i 3| + |b i 0|≤1) :
    coeffMass (polyOf b') (Fintype.card K) ≤
      16*((Fintype.card K:ℝ)+1)^2*coeffMass (polyOf b) (Fintype.card K) := by
  rw [poly_linear,poly_linear,funext h0]
  exact linPoly_change _ _ _ i (fun j hj=>by rw [he j hj]) hr ha hsize

theorem P_slot_ratio (x y z:K→Fin 4) (i:K) (he:∀ j, j≠i → y j=z j) :
    P x z≤16*((Fintype.card K:ℝ)+1)^2*P x y := by
  rw [P_mass,P_mass,←mul_div_assoc,mul_add]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add
  · apply coeffMass_slot _ _ i
    · intro j; simp [rowCoeff,a_const]
    · intro j hj; funext a; simp [rowCoeff,he j hj]
    · change 1/4≤|localAmp (x i) (y i) 1+localAmp (x i) (y i) 2+localAmp (x i) (y i) 3|
      rcases r_cases (x i) (y i) with h|h <;> norm_num [h]
    · change |localAmp (x i) (y i) 0|≤_
      rw [a_const]
      rcases r_cases (x i) (y i) with h|h <;> norm_num [rowCoeff,h]
    · change |localAmp (x i) (z i) 1+localAmp (x i) (z i) 2+localAmp (x i) (z i) 3| + |localAmp (x i) (y i) 0|≤1
      rw [a_const]
      rcases r_cases (x i) (z i) with h|h <;> norm_num [h]
  · have h0 (w:K→Fin 4) (j:K):signedRowCoeff x w j 0=1/4 := by simp [signedRowCoeff,rowCoeff,sgn,a_const]
    apply coeffMass_slot _ _ i
    · intro j; rw [h0,h0]
    · intro j hj; funext a; simp [signedRowCoeff,rowCoeff,he j hj]
    · rcases sr_cases (x i) (y i) with h|h <;> norm_num [signedRowCoeff,rowCoeff,h]
    · rw [h0]
      rcases sr_cases (x i) (y i) with h|h <;> norm_num [signedRowCoeff,rowCoeff,h]
    · rw [h0]
      rcases sr_cases (x i) (z i) with h|h <;> norm_num [signedRowCoeff,rowCoeff,h]

end Slots
#print axioms P_slot_ratio
#print axioms factor_recover
#print axioms factor_change
end FractalSwitch
