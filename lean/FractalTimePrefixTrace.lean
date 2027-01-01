import FractalTimeGroupedSpatialTV

/-! Exact suffix trace of the coherent/dephased spectral sector, with an
arbitrary specified position word on the retained prefix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Classical Filter
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalProduct FractalEmpirical FractalTimeCLT FractalDensitySpectrum FractalWindowKernel
variable {V K J R L:Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [Fintype J] [Fintype R] [Fintype L]

theorem coherentWord_split_prefix (U:Matrix V V ℂ) (x:V) (P:(K→V)→Prop)
    (e:J⊕R≃K) (a:J→V) (y:R→V):
    coherentWord U x P (splitWordEquiv e (a,y))=
      ∑ z:R→V, (tensor (K:=R) U) y z*((∏ i,conj (U x (z i)))*
          coherentWord U x (fun w:J→V=>P (splitWordEquiv e (w,z))) a) := by
  unfold coherentWord
  let F:=splitWordEquiv (V:=V) e
  let g:(K→V)→ℂ:=fun w=>if P w then ∏ i,U (F (a,y) i) (w i)*conj (U x (w i)) else 0
  change (∑ w,g w)=_
  rw [←F.sum_comp g,Fintype.sum_prod_type,sum_comm]
  unfold g
  apply sum_congr rfl
  intro z hz
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro w hw
  have hsplit:
      (∏ i,U (F (a,y) i) (F (w,z) i)*conj (U x (F (w,z) i)))=
      (∏ j:J,U (a j) (w j)*conj (U x (w j)))*(∏ r:R,U (y r) (z r)*conj (U x (z r))) := by
    rw [←e.prod_comp (fun i=>U (F (a,y) i) (F (w,z) i)*conj (U x (F (w,z) i))),Fintype.prod_sum_type]
    simp only [F,splitWord_inl,splitWord_inr]
  rw [hsplit]
  change (if P (splitWordEquiv e (w,z)) then _ else 0)=_
  by_cases hp:P (splitWordEquiv e (w,z))
  · simp only [hp,if_true,tensor,prod_mul_distrib]; ring
  · simp [hp]

theorem coherentWord_suffix_trace (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V)
    (P:(K→V)→Prop) (e:J⊕R≃K) (a:J→V) :
    (∑ y:R→V,Complex.normSq (coherentWord U x P (splitWordEquiv e (a,y))))=
      ∑ z:R→V,prob (fun i=>Complex.normSq (U x i)) z *
        Complex.normSq (coherentWord U x (fun w:J→V=>P (splitWordEquiv e (w,z))) a) := by
  let W:Matrix (R→V) (R→V) ℂ:=tensor (K:=R) U
  have hW:Wᴴ*W=1:=tensor_isometry U hU
  have hg:Wᴴ*W=Matrix.diagonal (fun _ :R→V=>(1:ℂ)):=by rw [hW,Matrix.diagonal_one]
  let b:(R→V)→ℂ:=fun z=>(∏ i,conj (U x (z i)))*
          coherentWord U x (fun w:J→V=>P (splitWordEquiv e (w,z))) a
  have h:=wave_normSq_sum W (fun _=>1) hg b
  have he (y:R→V):wave W b y=coherentWord U x P (splitWordEquiv e (a,y)) :=
    (coherentWord_split_prefix U x P e a y).symm
  simp_rw [he,one_mul] at h
  rw [h]
  apply sum_congr rfl
  intro z _
  simp [b,prob,Complex.normSq_conj,map_prod]

theorem dephasedWord_suffix_trace (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V)
    (P:(K→V)→L→Prop) (e:J⊕R≃K) (a:J→V) :
    (∑ y:R→V,dephasedWord U x P (splitWordEquiv e (a,y)))=
      ∑ z:R→V,prob (fun i=>Complex.normSq (U x i)) z *
        dephasedWord U x (fun w:J→V=>P (splitWordEquiv e (w,z))) a := by
  unfold dephasedWord
  rw [sum_comm]
  simp_rw [coherentWord_suffix_trace U hU x _ e a]
  rw [sum_comm]
  simp_rw [mul_sum]

#print axioms coherentWord_split_prefix
#print axioms coherentWord_suffix_trace
#print axioms dephasedWord_suffix_trace
end FractalTimeGrouping
