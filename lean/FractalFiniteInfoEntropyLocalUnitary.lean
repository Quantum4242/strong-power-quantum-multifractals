import FractalFiniteInfoEntropyGraphQMI
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix Kronecker ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalDensityMarginals FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {S R:Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

def tensorUnitary (U:unitary (Matrix S S ℂ)) (V:unitary (Matrix R R ℂ)) :
    unitary (Matrix (S×R) (S×R) ℂ) :=
  ⟨(U:Matrix S S ℂ) ⊗ₖ (V:Matrix R R ℂ),by
    rw [Unitary.mem_iff]
    constructor
    · rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,
        ←Matrix.star_eq_conjTranspose,←Matrix.star_eq_conjTranspose,
        Unitary.coe_star_mul_self,Unitary.coe_star_mul_self,Matrix.one_kronecker_one]
    · rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,
        ←Matrix.star_eq_conjTranspose,←Matrix.star_eq_conjTranspose,
        ←Unitary.coe_star,←Unitary.coe_star,Unitary.coe_mul_star_self,Unitary.coe_mul_star_self,
        Matrix.one_kronecker_one]⟩

lemma tensorLeft_entry (U:unitary (Matrix S S ℂ)) (ρ:Matrix (S×R) (S×R) ℂ) (i j:S) (k l:R):
    conjugate (tensorUnitary U (1:unitary (Matrix R R ℂ))) ρ (i,k) (j,l)=
      ∑ a:S, ∑ b:S, conj ((U:Matrix S S ℂ) a i)*ρ (a,k) (b,l)*(U:Matrix S S ℂ) b j := by
  rw [conjugate,Unitary.conjStarAlgAut_star_apply]
  simp [tensorUnitary,Matrix.conjTranspose_kronecker,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ b:R, if b=k then conj ((U:Matrix S S ℂ) x i)*ρ (x,k) (a,l)*(U:Matrix S S ℂ) a j else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h:b=k <;> simp [h]
    _ = _ := by simp

lemma tensorRight_entry (V:unitary (Matrix R R ℂ)) (ρ:Matrix (S×R) (S×R) ℂ) (i j:S) (k l:R):
    conjugate (tensorUnitary (1:unitary (Matrix S S ℂ)) V) ρ (i,k) (j,l)=
      ∑ a:R, ∑ b:R, conj ((V:Matrix R R ℂ) a k)*ρ (i,a) (j,b)*(V:Matrix R R ℂ) b l := by
  rw [conjugate,Unitary.conjStarAlgAut_star_apply]
  simp [tensorUnitary,Matrix.conjTranspose_kronecker,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ b:S, if b=i then conj ((V:Matrix R R ℂ) x k)*ρ (i,x) (j,a)*(V:Matrix R R ℂ) a l else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h:b=i <;> simp [h]
    _ = _ := by simp

lemma row_unitary_sum {T:Type*} [Fintype T] [DecidableEq T] (U:unitary (Matrix T T ℂ)) (a b:T):
    ∑ k:T,conj ((U:Matrix T T ℂ) a k)*(U:Matrix T T ℂ) b k =
      if a=b then 1 else 0 := by
  have h:=congrArg (fun M:Matrix T T ℂ=>M b a) (Unitary.coe_mul_star_self U)
  simp only [Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply] at h
  simpa [mul_comm,eq_comm] using h

lemma leftReduction_leftAction (U:unitary (Matrix S S ℂ)) (ρ:Matrix (S×R) (S×R) ℂ):
    leftReduction (conjugate (tensorUnitary U (1:unitary (Matrix R R ℂ))) ρ)=conjugate U (leftReduction ρ) := by
  ext i j
  simp only [leftReduction,tensorLeft_entry]
  rw [conjugate,Unitary.conjStarAlgAut_star_apply]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  change (∑ k:R,∑ a:S,∑ b:S,conj ((U:Matrix S S ℂ) a i)*ρ (a,k) (b,k)*(U:Matrix S S ℂ) b j)=
    ∑ b:S,(∑ a:S,conj ((U:Matrix S S ℂ) a i)*(∑ k:R,ρ (a,k) (b,k)))*(U:Matrix S S ℂ) b j
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ a:S,∑ k:R,∑ b:S,conj ((U:Matrix S S ℂ) a i)*ρ (a,k) (b,k)*(U:Matrix S S ℂ) b j := Finset.sum_comm
    _ = ∑ a:S,∑ b:S,∑ k:R,conj ((U:Matrix S S ℂ) a i)*ρ (a,k) (b,k)*(U:Matrix S S ℂ) b j := by
      apply sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ b:S,∑ a:S,∑ k:R,conj ((U:Matrix S S ℂ) a i)*ρ (a,k) (b,k)*(U:Matrix S S ℂ) b j := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      rw [Finset.sum_mul]

lemma rightReduction_rightAction (V:unitary (Matrix R R ℂ)) (ρ:Matrix (S×R) (S×R) ℂ):
    rightReduction (conjugate (tensorUnitary (1:unitary (Matrix S S ℂ)) V) ρ)=conjugate V (rightReduction ρ) := by
  ext i j
  simp only [rightReduction,tensorRight_entry]
  rw [conjugate,Unitary.conjStarAlgAut_star_apply]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  change (∑ k:S,∑ a:R,∑ b:R,conj ((V:Matrix R R ℂ) a i)*ρ (k,a) (k,b)*(V:Matrix R R ℂ) b j)=
    ∑ b:R,(∑ a:R,conj ((V:Matrix R R ℂ) a i)*(∑ k:S,ρ (k,a) (k,b)))*(V:Matrix R R ℂ) b j
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ a:R,∑ k:S,∑ b:R,conj ((V:Matrix R R ℂ) a i)*ρ (k,a) (k,b)*(V:Matrix R R ℂ) b j := Finset.sum_comm
    _ = ∑ a:R,∑ b:R,∑ k:S,conj ((V:Matrix R R ℂ) a i)*ρ (k,a) (k,b)*(V:Matrix R R ℂ) b j := by
      apply sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ b:R,∑ a:R,∑ k:S,conj ((V:Matrix R R ℂ) a i)*ρ (k,a) (k,b)*(V:Matrix R R ℂ) b j := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      rw [Finset.sum_mul]

lemma leftReduction_rightAction (V:unitary (Matrix R R ℂ)) (ρ:Matrix (S×R) (S×R) ℂ):
    leftReduction (conjugate (tensorUnitary (1:unitary (Matrix S S ℂ)) V) ρ)=leftReduction ρ := by
  ext i j
  simp only [leftReduction,tensorRight_entry]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a:R, ∑ b:R, ∑ k:R, (conj ((V:Matrix R R ℂ) a k)*(V:Matrix R R ℂ) b k)*ρ (i,a) (j,b) := by
      apply sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp_rw [←Finset.sum_mul,row_unitary_sum]
      simp [ite_mul,eq_comm]

lemma rightReduction_leftAction (U:unitary (Matrix S S ℂ)) (ρ:Matrix (S×R) (S×R) ℂ):
    rightReduction (conjugate (tensorUnitary U (1:unitary (Matrix R R ℂ))) ρ)=rightReduction ρ := by
  ext i j
  simp only [rightReduction,tensorLeft_entry]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a:S, ∑ b:S, ∑ k:S, (conj ((U:Matrix S S ℂ) a k)*(U:Matrix S S ℂ) b k)*ρ (a,i) (b,j) := by
      apply sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp_rw [←Finset.sum_mul,row_unitary_sum]
      simp [ite_mul,eq_comm]

lemma tensorConjugate_factor (U:unitary (Matrix S S ℂ)) (V:unitary (Matrix R R ℂ))
    (ρ:Matrix (S×R) (S×R) ℂ):
    conjugate (tensorUnitary U V) ρ=
      conjugate (tensorUnitary U (1:unitary (Matrix R R ℂ)))
        (conjugate (tensorUnitary (1:unitary (Matrix S S ℂ)) V) ρ) := by
  simp only [conjugate,Unitary.conjStarAlgAut_star_apply,tensorUnitary,Subtype.coe_mk,OneMemClass.coe_one]
  have h:(1:Matrix S S ℂ) ⊗ₖ (V:Matrix R R ℂ) * ((U:Matrix S S ℂ) ⊗ₖ (1:Matrix R R ℂ))=
      (U:Matrix S S ℂ) ⊗ₖ (V:Matrix R R ℂ):=by
    rw [←Matrix.mul_kronecker_mul,one_mul,mul_one]
  rw [←h,star_mul]
  simp only [Matrix.mul_assoc]

def matrixQMI (ρ:Matrix (S×R) (S×R) ℂ):ℝ :=
    rootEntropy (leftReduction ρ).charpoly+rootEntropy (rightReduction ρ).charpoly-rootEntropy ρ.charpoly

/-- Exact local-basis invariance of quantum mutual information, including
both physical partial trace transformations. -/
theorem matrixQMI_localUnitary (U:unitary (Matrix S S ℂ)) (V:unitary (Matrix R R ℂ))
    (ρ:Matrix (S×R) (S×R) ℂ):
    matrixQMI (conjugate (tensorUnitary U V) ρ)=matrixQMI ρ := by
  unfold matrixQMI
  rw [conjugate_charpoly,tensorConjugate_factor,leftReduction_leftAction,leftReduction_rightAction,
    rightReduction_leftAction,rightReduction_rightAction,conjugate_charpoly,conjugate_charpoly]

theorem observedQMI_localUnitary (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (T:ℝ)
    (U:unitary (Matrix S S ℂ)) (V:unitary (Matrix R R ℂ)):
    matrixQMI (conjugate (tensorUnitary U V) (timedJoint ν E F a b T))=
      observedQMI ν E F a b T := by
  rw [matrixQMI_localUnitary]
  unfold matrixQMI observedQMI
  simp_rw [←rootEntropy_charpoly]

#print axioms matrixQMI_localUnitary
#print axioms observedQMI_localUnitary
end FractalFiniteInfoEntropy
