import FractalTimePhysical
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate Matrix
namespace FractalTimeGrouping
variable {S R X L:Type*} [Fintype S] [Fintype R] [Fintype X] [Fintype L] [DecidableEq R]

theorem blockMatch_parseval (U:Matrix X R ℂ) (hU:Uᴴ*U=1) (p:S→ℝ) (b:R→ℂ)
    (P:S→R→L→Prop) (k:L):
    ∑ y:X,Complex.normSq (∑ z,U y z*(b z*(∑ i,if P i z k then (p i:ℂ) else 0)))=
      ∑ z,Complex.normSq (b z)*(∑ i,if P i z k then p i else 0)^2 := by
  have hgram:Uᴴ*U=Matrix.diagonal (fun _ :R=>(1:ℂ)):=by
    rw [hU,Matrix.diagonal_one]
  have h:=wave_normSq_sum U (fun _=>1) hgram (fun z=>b z*(∑ i,if P i z k then (p i:ℂ) else 0))
  unfold wave at h
  rw [h]
  apply sum_congr rfl
  intro z hz
  rw [one_mul,Complex.normSq_mul]
  congr 1
  have he:(∑ i,if P i z k then (p i:ℂ) else 0)=((∑ i,if P i z k then p i else 0:ℝ):ℂ):=by
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> simp
  rw [he,Complex.normSq_ofReal]
  ring

theorem partition_block_collision (p:S→ℝ) (hp:∀ i,0≤p i)
    (P:S→L→Prop) (E:S→ℝ) (hunique:∀ i k l,P i k→P i l→k=l)
    (hE:∀ i j k,P i k→P j k→E i=E j):
    ∑ k:L,(∑ i:S,if P i k then p i else 0)^2≤
      ∑ i:S,∑ j:S,if E i=E j then p i*p j else 0 := by
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  by_cases h:E i=E j
  · rw [if_pos h]
    by_cases he:∃ k,P i k∧P j k
    · obtain ⟨k,hki,hkj⟩:=he
      rw [sum_eq_single k]
      · simp [hki,hkj]
      · intro l hl hne
        have hnil:¬P i l:=fun h=>hne (hunique i l k h hki)
        simp [hnil]
      · simp
    · have he' (k:L):¬(P i k∧P j k):=fun hh=>he ⟨k,hh⟩
      have hz:∀ k:L,(if P i k then p i else 0)*(if P j k then p j else 0)=0:=by
        intro k
        by_cases hi:P i k
        · have hj:¬P j k:=fun hj=>he' k ⟨hi,hj⟩
          simp [hi,hj]
        · simp [hi]
      simp [hz,mul_nonneg,hp]
  · rw [if_neg h]
    have hz:∀ k:L,(if P i k then p i else 0)*(if P j k then p j else 0)=0:=by
      intro k
      by_cases hi:P i k
      · have hj:¬P j k:=fun hj=>h (hE i j k hi hj)
        simp [hi,hj]
      · simp [hi]
    simp [hz]

theorem dephased_block_match_bound (U:Matrix X R ℂ) (hU:Uᴴ*U=1)
    (p:S→ℝ) (hp:∀ i,0≤p i) (b:R→ℂ) (hb:∑ z,Complex.normSq (b z)=1)
    (P:S→R→L→Prop) (E:S→ℝ) (F:R→ℝ)
    (hunique:∀ i z k l,P i z k→P i z l→k=l)
    (hE:∀ i j z k,P i z k→P j z k→E i*F z=E j*F z)
    (hF:∀ z,b z≠0→F z≠0):
    ∑ k:L,∑ y:X,Complex.normSq (∑ z,U y z*(b z*(∑ i,if P i z k then (p i:ℂ) else 0)))≤
      ∑ i:S,∑ j:S,if E i=E j then p i*p j else 0 := by
  simp_rw [blockMatch_parseval U hU p b P]
  rw [sum_comm]
  simp_rw [←Finset.mul_sum]
  rw [←one_mul (∑ i:S,∑ j:S,if E i=E j then p i*p j else 0),←hb,Finset.sum_mul]
  apply sum_le_sum
  intro z hz
  by_cases h:b z=0
  · simp [h]
  · apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
    apply partition_block_collision p hp (fun i k=>P i z k) E
    · exact fun i k l=>hunique i z k l
    · intro i j k hi hj
      exact mul_right_cancel₀ (hF z h) (hE i j z k hi hj)

#print axioms blockMatch_parseval
#print axioms partition_block_collision
#print axioms dephased_block_match_bound

theorem local_source_block_readout {Y:Type*} (U:Matrix Y S ℂ) (W:Matrix X R ℂ)
    (x:Y) (b:R→ℂ) (P:S→R→L→Prop) (k:L) (y:X):
    (∑ i:S,∑ z:R,if P i z k then
        U x i*W y z*(conj (U x i)*b z) else 0)=
    ∑ z:R,W y z*(b z*(∑ i:S,if P i z k then (Complex.normSq (U x i):ℂ) else 0)) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases h:P i z k
  · simp only [h,if_true,←Complex.mul_conj]
    ring
  · simp [h]

#print axioms local_source_block_readout
end FractalTimeGrouping
