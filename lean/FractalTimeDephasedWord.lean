import FractalTimeWordLeak
import FractalTimeBlockMatch
import FractalTimeHamming
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Classical
open scoped BigOperators Matrix ComplexConjugate
namespace FractalTimeGrouping
open FractalProduct FractalEmpirical FractalTimeCLT
variable {V K J R L:Type*} [Fintype V] [DecidableEq V] [Fintype K] [Fintype J] [Fintype R] [Fintype L]

def splitWordEquiv (e:J⊕R≃K):((J→V)×(R→V))≃(K→V):=
  (Equiv.sumArrowEquivProdArrow J R V).symm.trans (e.arrowCongr (Equiv.refl V))

theorem splitWord_inl (e:J⊕R≃K) (w:J→V) (z:R→V) (j:J):
    splitWordEquiv e (w,z) (e (Sum.inl j))=w j:=by
  simp [splitWordEquiv,Equiv.arrowCongr_apply,Equiv.sumArrowEquivProdArrow]

theorem splitWord_inr (e:J⊕R≃K) (w:J→V) (z:R→V) (r:R):
    splitWordEquiv e (w,z) (e (Sum.inr r))=z r:=by
  simp [splitWordEquiv,Equiv.arrowCongr_apply,Equiv.sumArrowEquivProdArrow]

theorem product_split_word {M:Type*} [CommMonoid M] (e:J⊕R≃K)
    (f:V→M) (w:J→V) (z:R→V):
    (∏ i,f (splitWordEquiv e (w,z) i))=(∏ j,f (w j))*(∏ r,f (z r)):=by
  rw [←e.prod_comp (fun i=>f (splitWordEquiv e (w,z) i)),Fintype.prod_sum_type]
  simp only [splitWord_inl,splitWord_inr]

def dephasedWord (U:Matrix V V ℂ) (x:V) (P:(K→V)→L→Prop) (y:K→V):ℝ :=
  ∑ l,Complex.normSq (coherentWord U x (fun w=>P w l) y)

theorem coherentWord_split_source (U:Matrix V V ℂ) (x:V) (P:(K→V)→Prop)
    (e:J⊕R≃K) (y:R→V):
    coherentWord U x P (splitWordEquiv e (fun _=>x,y))=
      ∑ z:R→V, (tensor (K:=R) U) y z*((∏ i,conj (U x (z i)))*
          ∑ w:J→V,if P (splitWordEquiv e (w,z)) then (prob (fun i=>Complex.normSq (U x i)) w:ℂ) else 0) := by
  unfold coherentWord
  let F:=splitWordEquiv (V:=V) e
  let g:(K→V)→ℂ:=fun w=>if P w then ∏ i,U (F (fun _=>x,y) i) (w i)*conj (U x (w i)) else 0
  change (∑ w,g w)=_
  rw [←F.sum_comp g,Fintype.sum_prod_type,sum_comm]
  unfold g
  apply sum_congr rfl
  intro z hz
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro w hw
  have hsplit:
      (∏ i,U (F (fun _=>x,y) i) (F (w,z) i)*conj (U x (F (w,z) i)))=
      (∏ j:J,U x (w j)*conj (U x (w j)))*(∏ r:R,U (y r) (z r)*conj (U x (z r))) := by
    rw [←e.prod_comp (fun i=>U (F (fun _=>x,y) i) (F (w,z) i)*conj (U x (F (w,z) i))),Fintype.prod_sum_type]
    simp only [F,splitWord_inl,splitWord_inr]
  rw [hsplit]
  change (if P (splitWordEquiv e (w,z)) then _ else 0)=_
  by_cases hp:P (splitWordEquiv e (w,z))
  · simp only [hp,if_true,tensor,prod_mul_distrib,Complex.mul_conj,prob,Complex.ofReal_prod]
    ring
  · simp [hp]

theorem dephasedWord_match_split (U:Matrix V V ℂ) (x:V) (P:(K→V)→L→Prop)
    (e:J⊕R≃K):
    eventMass (dephasedWord U x P) (fun y=>∀ j:J,y (e (Sum.inl j))=x)=
      ∑ l:L,∑ y:R→V,Complex.normSq
        (∑ z:R→V,(tensor (K:=R) U) y z*((∏ i,conj (U x (z i)))*
          ∑ w:J→V,if P (splitWordEquiv e (w,z)) l then (prob (fun i=>Complex.normSq (U x i)) w:ℂ) else 0)) := by
  unfold eventMass
  let F:=splitWordEquiv (V:=V) e
  let g:(K→V)→ℝ:=fun y=>if ∀ j:J,y (e (Sum.inl j))=x then dephasedWord U x P y else 0
  change (∑ y,g y)=_
  rw [←F.sum_comp g,Fintype.sum_prod_type]
  unfold g
  simp only [F,splitWord_inl]
  rw [sum_eq_single (fun _=>x)]
  · simp [dephasedWord,coherentWord_split_source]
    exact sum_comm
  · intro w hw hne
    have h:¬∀ j:J,w j=x:=fun h=>hne (funext h)
    simp [h]
  · simp

#print axioms splitWord_inl
#print axioms splitWord_inr
#print axioms product_split_word
#print axioms coherentWord_split_source
#print axioms dephasedWord_match_split

theorem actual_dephased_match_bound (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V)
    (hu:∑ i,Complex.normSq (U x i)=1) (E:V→ℝ)
    (hE0:∀ i,U x i≠0→E i≠0) (P:(K→V)→L→Prop)
    (hunique:∀ w l l',P w l→P w l'→l=l')
    (henergy:∀ w v l,P w l→P v l→(∏ i,E (w i))=(∏ i,E (v i)))
    (e:J⊕R≃K):
    eventMass (dephasedWord U x P) (fun y=>∀ j:J,y (e (Sum.inl j))=x)≤
      ∑ w:J→V,∑ v:J→V,if (∏ j,E (w j))=(∏ j,E (v j)) then
        prob (fun i=>Complex.normSq (U x i)) w*prob (fun i=>Complex.normSq (U x i)) v else 0 := by
  rw [dephasedWord_match_split]
  let W:Matrix (R→V) (R→V) ℂ:=tensor (K:=R) U
  let b:(R→V)→ℂ:=fun z=>∏ i,conj (U x (z i))
  let p:(J→V)→ℝ:=prob (fun i=>Complex.normSq (U x i))
  let Q:(J→V)→(R→V)→L→Prop:=fun w z l=>P (splitWordEquiv e (w,z)) l
  have hb:(∑ z,Complex.normSq (b z))=1:=by
    unfold b
    simp only [map_prod,Complex.normSq_conj]
    rw [←Fintype.prod_sum (fun (_:R) i=>Complex.normSq (U x i))]
    simp [hu]
  have hW:Wᴴ*W=1:=tensor_isometry U hU
  have hp:∀ w,0≤p w:=prob_nonneg _ (fun _=>Complex.normSq_nonneg _)
  have hF:∀ z,b z≠0→(∏ i,E (z i))≠0:=by
    intro z hz
    apply prod_ne_zero_iff.mpr
    intro i hi
    apply hE0
    intro hh
    apply hz
    unfold b
    exact prod_eq_zero hi (by simp [hh])
  have heq:∀ w v z l,Q w z l→Q v z l→(∏ j,E (w j))*(∏ i,E (z i))=(∏ j,E (v j))*(∏ i,E (z i)):=by
    intro w v z l hw hv
    have he:=henergy _ _ l hw hv
    rwa [product_split_word,product_split_word] at he
  exact dephased_block_match_bound W hW p hp b hb Q
    (fun w=>∏ j,E (w j)) (fun z=>∏ i,E (z i))
    (fun w z l l' h h'=>hunique (splitWordEquiv e (w,z)) l l' h h') heq hF

#print axioms actual_dephased_match_bound

theorem actual_dephased_embedding_bound (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V)
    (hu:∑ i,Complex.normSq (U x i)=1) (E:V→ℝ)
    (hE0:∀ i,U x i≠0→E i≠0) (P:(K→V)→L→Prop)
    (hunique:∀ w l l',P w l→P w l'→l=l')
    (henergy:∀ w v l,P w l→P v l→(∏ i,E (w i))=(∏ i,E (v i)))
    (e:J↪K):
    eventMass (dephasedWord U x P) (fun y=>∀ j:J,y (e j)=x)≤
      ∑ w:J→V,∑ v:J→V,if (∏ j,E (w j))=(∏ j,E (v j)) then
        prob (fun i=>Complex.normSq (U x i)) w*prob (fun i=>Complex.normSq (U x i)) v else 0 := by
  let R:Type _:= {i:K // i∉Set.range e}
  letI : Fintype R := Fintype.ofFinite R
  let ef:J⊕R≃K:=(Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl R)).trans
      (Equiv.sumCompl (fun i=>i∈Set.range e))
  have hinl (j:J):ef (Sum.inl j)=e j :=by rfl
  have hh:=actual_dephased_match_bound U hU x hu E hE0 P hunique henergy ef
  simpa [hinl] using hh

#print axioms actual_dephased_embedding_bound
end FractalTimeGrouping
