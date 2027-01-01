import FractalTimeSlowBlock
import FractalTimeReturn
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset Classical Filter
open scoped BigOperators ComplexConjugate Matrix Topology
namespace FractalTimeGrouping
open FractalProduct FractalEmpirical FractalTimeCLT
variable {V:Type*} [Fintype V] [DecidableEq V]

def coherentWord {K:Type*} [Fintype K] (U:Matrix V V ℂ) (x:V)
    (P:(K→V)→Prop) (y:K→V):ℂ :=
  ∑ w,if P w then (∏ i,U (y i) (w i)*conj (U x (w i))) else 0

theorem tensor_conjTranspose {K:Type*} [Fintype K] (U:Matrix V V ℂ):
    (tensor (K:=K) U)ᴴ=tensor Uᴴ := by
  ext x y
  simp [tensor,Matrix.conjTranspose_apply,map_prod]

theorem tensor_isometry {K:Type*} [Fintype K] (U:Matrix V V ℂ) (hU:Uᴴ*U=1):
    (tensor (K:=K) U)ᴴ * tensor U=1 := by
  rw [tensor_conjTranspose,←tensor_mul,hU,tensor_one]

theorem coherentWord_cons (U:Matrix V V ℂ) (x y:V) (n:ℕ)
    (P:(Fin (n+1)→V)→Prop) (v:Fin n→V):
    coherentWord U x P (Fin.cons (α:=fun _:Fin (n+1)=>V) y v)=
      slowBlockWave U (tensor (K:=Fin n) U) x (fun z=>∏ j,conj (U x (z j)))
        (fun i z=>P (Fin.cons (α:=fun _:Fin (n+1)=>V) i z)) y v := by
  unfold coherentWord slowBlockWave
  let e:=Fin.consEquiv (fun _:Fin (n+1)=>V)
  let g : (Fin (n+1)→V)→ℂ := fun w=>if P w then ∏ i,U ((Fin.cons (α:=fun _:Fin (n+1)=>V) y v) i) (w i)*conj (U x (w i)) else 0
  have hu : @Finset.univ (Fin (n+1)→V) (@Pi.instFintype (Fin (n+1)) (fun _=>V) (Classical.decEq _) _ _) = (Finset.univ : Finset (Fin (n+1)→V)) := congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [hu]
  change (∑ w,g w)=_
  rw [←e.sum_comp g,Fintype.sum_prod_type,sum_comm]
  unfold g
  apply sum_congr rfl
  intro z hz
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [e,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,tensor]
  by_cases h:P (Fin.cons (α:=fun _:Fin (n+1)=>V) i z)
  · simp [h,Finset.prod_mul_distrib]
    ring
  · simp [h]

theorem coherentWord_first_mismatch (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (n:ℕ)
    (P:(Fin (n+1)→V)→Prop):
    (∑ y:Fin (n+1)→V,if y 0=x then 0 else Complex.normSq (coherentWord U x P y))=
      ∑ z:Fin n→V,prob (fun i=>Complex.normSq (U x i)) z*
        (let r:=cutWeight (fun i=>Complex.normSq (U x i)) (fun i=>P (Fin.cons (α:=fun _:Fin (n+1)=>V) i z))
         r-r^2) := by
  let e:=Fin.consEquiv (fun _:Fin (n+1)=>V)
  rw [←e.sum_comp (fun y=>if y 0=x then 0 else Complex.normSq (coherentWord U x P y)),
    Fintype.sum_prod_type]
  simp only [e,Fin.consEquiv_apply,Fin.cons_zero,coherentWord_cons]
  have hh (y:V):(∑ v:Fin n→V,if y=x then 0 else Complex.normSq
      (slowBlockWave U (tensor (K:=Fin n) U) x (fun z=>∏ j,conj (U x (z j))) (fun i z=>P (Fin.cons (α:=fun _:Fin (n+1)=>V) i z)) y v))=
       if y=x then 0 else ∑ v:Fin n→V,Complex.normSq
      (slowBlockWave U (tensor (K:=Fin n) U) x (fun z=>∏ j,conj (U x (z j))) (fun i z=>P (Fin.cons (α:=fun _:Fin (n+1)=>V) i z)) y v) := by
    split_ifs <;> simp
  simp_rw [hh]
  let R:=Fin n→V
  let W:Matrix R R ℂ:=tensor (K:=Fin n) U
  have hw : Wᴴ*W=1 := by
    dsimp [W,R]
    convert tensor_isometry (K:=Fin n) U hU using 1
    ext i j
    simp only [Matrix.mul_apply]
    congr 1
    exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  have he:=@slowBlock_local_mismatch V R V R _ (inferInstanceAs (Fintype (Fin n→V))) _ (inferInstanceAs (Fintype (Fin n→V))) _ (inferInstanceAs (DecidableEq (Fin n→V))) _ U hU W hw x (fun z:Fin n→V=>∏ j,conj (U x (z j))) (fun i z=>P (Fin.cons (α:=fun _:Fin (n+1)=>V) i z))
  have hu : @Finset.univ (Fin n→V) (@Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _) = (Finset.univ : Finset (Fin n→V)) := congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  simpa [W,R,Complex.normSq_conj,prob] using he

#print axioms tensor_conjTranspose
#print axioms tensor_isometry
#print axioms coherentWord_cons
#print axioms coherentWord_first_mismatch

theorem coherentWord_threshold_mismatch (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V)
    (f:V→ℝ) (a:ℕ→ℝ) (z:ℝ)
    (hs:∑ i,Complex.normSq (U x i)=1)
    (h0:∑ i,Complex.normSq (U x i)*f i=0)
    (h1:∑ i,Complex.normSq (U x i)*(f i)^2=1)
    (lo hi:ℝ) (hb:∀ i,lo≤f i∧f i≤hi)
    (ha:Tendsto a atTop (𝓝 z)):
    Tendsto (fun n=>∑ y:Fin (n+1)→V,if y 0=x then 0 else
      Complex.normSq (coherentWord U x
        (fun w=>a n≤(Real.sqrt n)⁻¹*(∑ i,f (w i))) y)) atTop (𝓝 0) := by
  have h:=local_leak_tends_zero (fun i=>Complex.normSq (U x i)) f
      (fun _=>Complex.normSq_nonneg _) hs h0 h1 lo hi hb a z ha
  apply h.congr
  intro n
  rw [coherentWord_first_mismatch U hU x n]
  apply sum_congr rfl
  intro w hw
  have he (i:V):a n≤(Real.sqrt n)⁻¹*(∑ j,f ((Fin.cons (α:=fun _:Fin (n+1)=>V) i w) j)) ↔
    a n≤standardizedSum f n w+f i/Real.sqrt n := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,standardizedSum,div_eq_mul_inv]
    have hh:(Real.sqrt ↑n)⁻¹ * (f i+∑ j,f (w j)) =
      (Real.sqrt ↑n)⁻¹*(∑ j,f (w j))+f i*(Real.sqrt ↑n)⁻¹:=by ring
    rw [hh]
  have hr:cutWeight (fun i=>Complex.normSq (U x i)) (fun i=>a n≤(Real.sqrt n)⁻¹*(∑ j,f ((Fin.cons (α:=fun _:Fin (n+1)=>V) i w) j)))=
      cutWeight (fun i=>Complex.normSq (U x i)) (fun i=>a n≤standardizedSum f n w+f i/Real.sqrt n):=by
    unfold cutWeight
    apply sum_congr rfl
    intro i hi
    simp [he i]
  rw [hr]

#print axioms coherentWord_threshold_mismatch
end FractalTimeGrouping
