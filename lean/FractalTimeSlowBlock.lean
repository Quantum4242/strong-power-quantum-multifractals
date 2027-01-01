import FractalTimePhysical
import FractalTimeLocalLeak
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate Matrix
namespace FractalTimeGrouping
open FractalTimeCLT
variable {S R Y X:Type*} [Fintype S] [Fintype R] [Fintype Y] [Fintype X] [DecidableEq S] [DecidableEq R] [DecidableEq Y]

def slowBlockWave (U:Matrix Y S ℂ) (W:Matrix X R ℂ) (x:Y) (b:R→ℂ)
    (P:S→R→Prop) (y:Y) (v:X):ℂ :=
  ∑ z,W v z*(b z*(∑ i,if P i z then U y i*conj (U x i) else 0))

theorem slowBlock_rest_parseval (U:Matrix Y S ℂ) (W:Matrix X R ℂ) (hW:Wᴴ*W=1)
    (x:Y) (b:R→ℂ) (P:S→R→Prop) (y:Y):
    ∑ v,Complex.normSq (slowBlockWave U W x b P y v)=
      ∑ z,Complex.normSq (b z)*Complex.normSq (∑ i,if P i z then U y i*conj (U x i) else 0):=by
  have hg:Wᴴ*W=Matrix.diagonal (fun _ :R=>(1:ℂ)):=by rw [hW,Matrix.diagonal_one]
  have h:=wave_normSq_sum W (fun _=>1) hg
    (fun z=>b z*(∑ i,if P i z then U y i*conj (U x i) else 0))
  unfold wave at h
  simpa [slowBlockWave,Complex.normSq_mul] using h

theorem slowBlock_local_mismatch (U:Matrix Y S ℂ) (hU:Uᴴ*U=1)
    (W:Matrix X R ℂ) (hW:Wᴴ*W=1)
    (x:Y) (b:R→ℂ) (P:S→R→Prop):
    (∑ y:Y,if y=x then 0 else (∑ v:X,Complex.normSq (slowBlockWave U W x b P y v)))=
      ∑ z:R,Complex.normSq (b z)*
        (let r:=cutWeight (fun i=>Complex.normSq (U x i)) (fun i=>P i z)
         r-r^2) := by
  simp_rw [slowBlock_rest_parseval U W hW]
  have he (y:Y):(if y=x then 0 else
      ∑ z:R,Complex.normSq (b z)*Complex.normSq (∑ i,if P i z then U y i*conj (U x i) else 0))=
      ∑ z:R,Complex.normSq (b z)*(if y=x then 0 else Complex.normSq (∑ i,if P i z then U y i*conj (U x i) else 0)) := by
    split_ifs <;> simp
  simp_rw [he]
  rw [sum_comm]
  simp_rw [←mul_sum]
  apply sum_congr rfl
  intro z hz
  congr 1
  let r:=cutWeight (fun i=>Complex.normSq (U x i)) (fun i=>P i z)
  have htotal:∑ y:Y,Complex.normSq (∑ i,if P i z then U y i*conj (U x i) else 0)=r:=by
    have hg:Uᴴ*U=Matrix.diagonal (fun _ :S=>(1:ℂ)):=by rw [hU,Matrix.diagonal_one]
    have h:=wave_normSq_sum U (fun _=>1) hg (fun i=>if P i z then conj (U x i) else 0)
    unfold wave at h
    have hleft (y:Y): (∑ i, U y i*(if P i z then conj (U x i) else 0))=
        ∑ i,if P i z then U y i*conj (U x i) else 0 := by
      apply sum_congr rfl
      intro i hi
      split_ifs <;> simp
    simp_rw [hleft,one_mul] at h
    rw [h]
    unfold r cutWeight
    apply sum_congr rfl
    intro i hi
    by_cases hh:P i z <;> simp [hh,Complex.normSq_conj]
  have hmatch:Complex.normSq (∑ i,if P i z then U x i*conj (U x i) else 0)=r^2:=by
    have he:(∑ i,if P i z then U x i*conj (U x i) else 0)=(r:ℂ):=by
      unfold r cutWeight
      rw [Complex.ofReal_sum]
      apply sum_congr rfl
      intro i hi
      by_cases hh:P i z <;> simp [hh,Complex.mul_conj]
    rw [he,Complex.normSq_ofReal]
    ring
  have heq:(∑ y:Y,if y=x then 0 else Complex.normSq (∑ i,if P i z then U y i*conj (U x i) else 0))+
    Complex.normSq (∑ i,if P i z then U x i*conj (U x i) else 0)=
      ∑ y:Y,Complex.normSq (∑ i,if P i z then U y i*conj (U x i) else 0):=by
    let g : Y→ℝ:=fun y=>Complex.normSq (∑ i,if P i z then U y i*conj (U x i) else 0)
    change (∑ y,if y=x then 0 else g y)+g x=∑ y,g y
    have ht:(∑ y:Y,if y=x then g y else 0)=g x:=by simp
    rw [←ht,←sum_add_distrib]
    apply sum_congr rfl
    intro y hy
    by_cases h:y=x <;> simp [h]
  rw [htotal,hmatch] at heq
  linarith

#print axioms slowBlock_rest_parseval
#print axioms slowBlock_local_mismatch
end FractalTimeGrouping
