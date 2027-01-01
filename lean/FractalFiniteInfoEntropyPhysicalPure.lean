import FractalFiniteInfoEntropyPureUnitary

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix Kronecker ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalDensityMarginals FractalEntropyFinite FractalPairEntropy
open FractalPurity FractalProduct FractalPhysical FractalCesaro FractalSpectral FractalTimeCLT FractalIIDMoments
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V]

lemma tensor_conjTranspose {K:Type*} [Fintype K] (U:Matrix V V ℂ):
    (tensor (K:=K) U)ᴴ=tensor Uᴴ:=by
  ext a b
  change conj (∏ i,U (b i) (a i)) = ∏ i,conj (U (b i) (a i))
  exact map_prod (starRingEnd ℂ) _ _

lemma tensor_mul_dec {K:Type*} [Fintype K] [DecidableEq K] (A B:Matrix V V ℂ):
    tensor (K:=K) (A*B)=tensor (K:=K) A*tensor (K:=K) B:=by
  ext x y
  rw [Matrix.mul_apply]
  simp only [tensor,Matrix.mul_apply,←Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i v=>A (x i) v*B v (y i))

lemma tensor_one_dec {K:Type*} [Fintype K] [DecidableEq K]:
    tensor (K:=K) (1:Matrix V V ℂ)=1:=by
  ext x y
  by_cases h:x=y
  · subst y
    simp [tensor,Matrix.one_apply]
  · have hn:∃ i,x i≠y i:=by by_contra! hn; exact h (funext hn)
    obtain ⟨i,hi⟩:=hn
    unfold tensor
    rw [Matrix.one_apply,if_neg h]
    exact Finset.prod_eq_zero (mem_univ i) (by simp [Matrix.one_apply,hi])

lemma tensor_unitary_mem {K:Type*} [Fintype K] [DecidableEq K] (U:unitary (Matrix V V ℂ)):
    tensor (K:=K) (U:Matrix V V ℂ) ∈ unitary (Matrix (K→V) (K→V) ℂ):=by
  rw [Unitary.mem_iff]
  have hT:star (tensor (K:=K) (U:Matrix V V ℂ))= tensor (K:=K) (star (U:Matrix V V ℂ)) :=
    tensor_conjTranspose _
  have h1:star (U:Matrix V V ℂ)*(U:Matrix V V ℂ)=1:=Unitary.coe_star_mul_self U
  have h2:(U:Matrix V V ℂ)*star (U:Matrix V V ℂ)=1:=Unitary.coe_mul_star_self U
  constructor
  · exact (congrArg (fun M:Matrix (K→V) (K→V) ℂ=>M*tensor (K:=K) (U:Matrix V V ℂ)) hT).trans
      ((tensor_mul_dec (K:=K) _ _).symm.trans ((congrArg (tensor (K:=K)) h1).trans tensor_one_dec))
  · exact (congrArg (fun M:Matrix (K→V) (K→V) ℂ=>tensor (K:=K) (U:Matrix V V ℂ)*M) hT).trans
      ((tensor_mul_dec (K:=K) _ _).symm.trans ((congrArg (tensor (K:=K)) h2).trans tensor_one_dec))

def wordUnitary (n:ℕ) (U:unitary (Matrix V V ℂ)):unitary (Matrix (Fin n→V) (Fin n→V) ℂ):=
  ⟨tensor (K:=Fin n) (U:Matrix V V ℂ),tensor_unitary_mem (K:=Fin n) U⟩


lemma matrixPureOrder_phase {S R:Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (M:Matrix S R ℂ) (z:ℂ) (hz:‖z‖=1) (q:ℝ):
    matrixPureOrder (z • M) q=matrixPureOrder M q:=by
  have h:(z • M)*(z • M)ᴴ=M*Mᴴ:=by
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have h: z*star z=1:=by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz];norm_num
    rw [h,one_smul]
  unfold matrixPureOrder
  rw [h]

/-- Coefficient matrix of the actual evolution on the physical strong
product with the vertex coordinates split into the two given blocks. -/
def strongVertexCoeff (B:Matrix V V ℂ) (a b:ℕ) (x:V) (t:ℝ) :
    Matrix (Fin a→V) (Fin b→V) ℂ :=
  fun i j=>letI : DecidableEq (Fin (a+b)) := Classical.decEq _; CyclePilotMatrix.evolution (strongAdj (K:=Fin (a+b)) B) t (Fin.append i j) (fun _=>x)

def vertexAmp (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) : V→ℂ :=
  fun i=>conj ((specBasis B hB:Matrix V V ℂ) x i)

lemma strongVertexCoeff_eq (B:Matrix V V ℂ) (hB:B.IsHermitian) (a b:ℕ) (x:V) (c t:ℝ):
    strongVertexCoeff B a b x (c*t)=phase (-c) t •
      ((wordUnitary a hB.eigenvectorUnitary:Matrix (Fin a→V) (Fin a→V) ℂ) *
        coeffMat (fun u:Fin a→V=>c*energy hB.eigenvalues u) (energy (K:=Fin b) hB.eigenvalues)
          (wordAmp (vertexAmp B hB x)) (wordAmp (vertexAmp B hB x)) t *
        (wordUnitary b hB.eigenvectorUnitary:Matrix (Fin b→V) (Fin b→V) ℂ)ᵀ) := by
  ext i j
  unfold strongVertexCoeff
  rw [physical_amp B (specBasis B hB) hB.eigenvalues (spec_decomposition B hB)]
  unfold amplitude
  have hD : @Pi.instFintype (Fin (a+b)) (fun _=>V) (fun i j=>Classical.propDecidable (i=j)) (Fin.fintype (a+b)) (fun _=>inferInstance) = (inferInstance:Fintype (Fin (a+b)→V)) := Subsingleton.elim _ _
  rw [hD]
  rw [←(Fin.appendEquiv a b).sum_comp _,Fintype.sum_prod_type]
  simp only [Fin.appendEquiv_apply,ampCoeff,energy,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,coeffMat,wordUnitary,tensor,
    wordAmp,vertexAmp]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [show ∀ w, (↑(specBasis B hB)⁻¹:Matrix V V ℂ) w x =
    conj ((specBasis B hB:Matrix V V ℂ) x w) from fun _=>rfl]
  rw [scaled_phase]
  simp only [energy,Finset.prod_mul_distrib]
  have hphase : c*((∏ i, hB.eigenvalues (v i))*(∏ i, hB.eigenvalues (u i)))=
      (c*(∏ i,hB.eigenvalues (v i)))*(∏ i,hB.eigenvalues (u i)) := by ring
  rw [hphase]
  have hu : (specBasis B hB:Matrix V V ℂ)=(hB.eigenvectorUnitary:Matrix V V ℂ):=rfl
  simp only [hu]
  ring


/-- The actual vertex-coordinate strong-product pure-state entanglement
equals the spectral coefficient expression; the global identity shift
phase and both local product eigenbases cancel exactly. -/
theorem strongVertex_pureOrder (B:Matrix V V ℂ) (hB:B.IsHermitian) (a b:ℕ) (x:V) (c t q:ℝ):
    matrixPureOrder (strongVertexCoeff B a b x (c*t)) q =
      pureOrder (fun u:Fin a→V=>c*energy hB.eigenvalues u) (energy (K:=Fin b) hB.eigenvalues)
        (wordAmp (vertexAmp B hB x)) (wordAmp (vertexAmp B hB x)) t q := by
  letI:Nonempty V:=⟨x⟩
  rw [strongVertexCoeff_eq B hB a b x c t,matrixPureOrder_phase _ _ (phase_norm _ _)]
  exact pureOrder_localUnitary _ _ _ _ _ _ _ _

#print axioms strongVertexCoeff_eq
#print axioms strongVertex_pureOrder
end FractalFiniteInfoEntropy
