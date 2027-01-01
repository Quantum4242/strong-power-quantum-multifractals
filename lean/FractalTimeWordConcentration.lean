import FractalTimeWordLeak
import FractalTimeHamming
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset Classical Filter
open scoped BigOperators ComplexConjugate Matrix Topology
namespace FractalTimeGrouping
open FractalProduct FractalEmpirical FractalTimeCLT
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem coherentWord_perm {K:Type*} [Fintype K] (U:Matrix V V ℂ) (x:V)
    (P:(K→V)→Prop) (y:K→V) (e:K≃K) (hP:∀ w,P (w∘e)↔P w):
    coherentWord U x P (y∘e)=coherentWord U x P y := by
  let E:=Equiv.piCongrLeft (fun _:K=>V) e.symm
  have hE (w:K→V):E w=w∘e:=by funext i; simp [E,Function.comp_def,Equiv.piCongrLeft_apply]
  unfold coherentWord
  rw [←E.sum_comp (fun w=>if P w then ∏ i,U ((y∘e) i) (w i)*conj (U x (w i)) else 0)]
  apply sum_congr rfl
  intro w hw
  rw [hE]
  by_cases h:P w
  · have hh: P (w∘e):=(hP w).2 h
    simp only [h,hh,if_true,Function.comp_apply]
    exact e.prod_comp (fun i=>U (y i) (w i)*conj (U x (w i)))
  · have hh:¬P (w∘e):=fun hp=>h ((hP w).1 hp)
    simp [h,hh]

theorem coherentWord_mismatch_eq {K:Type*} [Fintype K] [DecidableEq K] (U:Matrix V V ℂ)
    (x:V) (P:(K→V)→Prop)
    (hP:∀ (e:K≃K) w,P (w∘e)↔P w) (i j:K):
    (∑ y:K→V,if y i=x then 0 else Complex.normSq (coherentWord U x P y))=
    ∑ y:K→V,if y j=x then 0 else Complex.normSq (coherentWord U x P y) := by
  let e:=Equiv.swap i j
  let E:=Equiv.piCongrLeft (fun _:K=>V) e.symm
  have hE (w:K→V):E w=w∘e:=by funext i; simp [E,Function.comp_def,Equiv.piCongrLeft_apply]
  rw [←E.sum_comp (fun y=>if y i=x then 0 else Complex.normSq (coherentWord U x P y))]
  apply sum_congr rfl
  intro y hy
  rw [hE,coherentWord_perm U x P y e (hP e)]
  simp [e,Function.comp_apply]

#print axioms coherentWord_perm
#print axioms coherentWord_mismatch_eq

def localMismatch (U:Matrix V V ℂ) (x:V) (f:V→ℝ) (a:ℕ→ℝ) (n:ℕ):ℝ :=
  ∑ y:Fin (n+1)→V,if y 0=x then 0 else
    Complex.normSq (coherentWord U x (fun w=>a n≤(Real.sqrt n)⁻¹*(∑ i,f (w i))) y)

def radiusFrac (U:Matrix V V ℂ) (x:V) (f:V→ℝ) (a:ℕ→ℝ) (n:ℕ):ℝ :=
  Real.sqrt (localMismatch U x f a n)+((n:ℝ)+1)⁻¹

theorem localMismatch_nonneg (U:Matrix V V ℂ) (x:V) (f:V→ℝ) (a:ℕ→ℝ) (n:ℕ):
    0≤localMismatch U x f a n := by
  unfold localMismatch
  exact sum_nonneg fun y _=>by split_ifs <;> simp [Complex.normSq_nonneg]

theorem threshold_hamming_concentration (U:Matrix V V ℂ) (x:V)
    (f:V→ℝ) (a:ℕ→ℝ) (n:ℕ):
    eventMass (fun y:Fin (n+1)→V=>Complex.normSq (coherentWord U x
        (fun w=>a n≤(Real.sqrt n)⁻¹*(∑ i,f (w i))) y))
      (fun y=>((n:ℝ)+1)*radiusFrac U x f a n≤mismatch (fun _=>x) y)
      ≤Real.sqrt (localMismatch U x f a n) := by
  let P: (Fin (n+1)→V)→Prop:=fun w=>a n≤(Real.sqrt n)⁻¹*(∑ i,f (w i))
  let p: (Fin (n+1)→V)→ℝ:=fun y=>Complex.normSq (coherentWord U x P y)
  let δ:=radiusFrac U x f a n
  let L:=localMismatch U x f a n
  have hδ:0<δ:=by unfold δ radiusFrac; positivity
  have hn:0<(n:ℝ)+1:=by positivity
  have h:=hamming_markov p (fun _=>Complex.normSq_nonneg _) (fun _=>x) (((n:ℝ)+1)*δ) (mul_pos hn hδ)
  have hP (e:Fin (n+1)≃Fin (n+1)) (w:Fin (n+1)→V):P (w∘e)↔P w := by
    unfold P
    simp only [Function.comp_apply]
    rw [e.sum_comp (fun i=>f (w i))]
  have hi (i:Fin (n+1)):eventMass p (fun y=>y i≠x)=L:=by
    unfold eventMass L localMismatch p
    have he:=coherentWord_mismatch_eq U x P hP i 0
    simpa [P,ite_not] using he
  have hclass: @Pi.instFintype (Fin (n+1)) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin (n+1)→V)) := Subsingleton.elim _ _
  rw [hclass] at h
  change (((n:ℝ)+1)*δ)*eventMass p (fun y=>((n:ℝ)+1)*δ≤mismatch (fun _=>x) y) ≤ ∑ i:Fin (n+1),eventMass p (fun y=>y i≠x) at h
  rw [show (∑ i:Fin (n+1),eventMass p (fun y=>y i≠x)) = ∑ _i:Fin (n+1), L from sum_congr rfl (fun i _=>hi i)] at h
  simp only [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  have hc:δ*eventMass p (fun y=>((n:ℝ)+1)*δ≤mismatch (fun _=>x) y)≤L:=by
    apply le_of_mul_le_mul_left _ hn
    simpa [mul_assoc] using h
  have hL:0≤L:=localMismatch_nonneg U x f a n
  have hs:Real.sqrt L*δ≥L:=by
    unfold δ radiusFrac
    change L≤Real.sqrt L*(Real.sqrt L+((n:ℝ)+1)⁻¹)
    nlinarith [Real.sq_sqrt hL,mul_nonneg (Real.sqrt_nonneg L) (inv_nonneg.mpr hn.le)]
  exact le_of_mul_le_mul_left (by linarith [hc,hs]) hδ

theorem coherent_hamming_tail_zero (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V)
    (f:V→ℝ) (a:ℕ→ℝ) (z:ℝ)
    (hs:∑ i,Complex.normSq (U x i)=1)
    (h0:∑ i,Complex.normSq (U x i)*f i=0)
    (h1:∑ i,Complex.normSq (U x i)*(f i)^2=1)
    (lo hi:ℝ) (hb:∀ i,lo≤f i∧f i≤hi)
    (ha:Tendsto a atTop (𝓝 z)):
    Tendsto (radiusFrac U x f a) atTop (𝓝 0) ∧
    Tendsto (fun n=>eventMass (fun y:Fin (n+1)→V=>Complex.normSq (coherentWord U x
        (fun w=>a n≤(Real.sqrt n)⁻¹*(∑ i,f (w i))) y))
      (fun y=>((n:ℝ)+1)*radiusFrac U x f a n≤mismatch (fun _=>x) y))
      atTop (𝓝 0) := by
  have h:=coherentWord_threshold_mismatch U hU x f a z hs h0 h1 lo hi hb ha
  have hL:Tendsto (localMismatch U x f a) atTop (𝓝 0):=h
  have hr:=hL.sqrt
  rw [Real.sqrt_zero] at hr
  constructor
  · have hinv:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=
      tendsto_inv_atTop_zero.comp (show Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop from by simpa [Function.comp_def,Nat.cast_add] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)))
    change Tendsto (fun n=>Real.sqrt (localMismatch U x f a n)+((n:ℝ)+1)⁻¹) atTop (𝓝 0)
    simpa using hr.add hinv
  · apply squeeze_zero _ _ hr
    · intro n
      unfold eventMass
      exact sum_nonneg fun y _=>by split_ifs <;> simp [Complex.normSq_nonneg]
    · exact threshold_hamming_concentration U x f a

#print axioms threshold_hamming_concentration
#print axioms coherent_hamming_tail_zero
end FractalTimeGrouping
