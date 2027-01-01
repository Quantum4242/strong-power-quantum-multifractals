import FractalFiniteInfoEntropyMarginals

noncomputable section
open Classical Finset
open scoped BigOperators ComplexOrder Matrix ComplexConjugate
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

def binaryWeight (δ:ℝ) (i:Fin 2) : ℝ := if i=0 then 1-δ else δ

def binaryMatrix (A B:Matrix S S ℂ) (i:Fin 2) := if i=0 then A else B

lemma binaryMatrix_psd (A B:Matrix S S ℂ) (ha:A.PosSemidef) (hb:B.PosSemidef) (i:Fin 2) :
    (binaryMatrix A B i).PosSemidef := by unfold binaryMatrix; split <;> assumption

lemma binaryMatrix_trace (A B:Matrix S S ℂ) (ha:A.trace=1) (hb:B.trace=1) (i:Fin 2) :
    (binaryMatrix A B i).trace=1 := by unfold binaryMatrix; split <;> assumption

def binaryMix (A B:Matrix S S ℂ) (δ:ℝ) : Matrix S S ℂ :=
  (((1-δ:ℝ):ℂ) • A)+(δ:ℂ) • B

lemma binaryMix_psd (A B:Matrix S S ℂ) (ha:A.PosSemidef) (hb:B.PosSemidef)
    (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1) : (binaryMix A B δ).PosSemidef :=
  (ha.smul (by exact_mod_cast sub_nonneg.mpr hδ1)).add (hb.smul (by exact_mod_cast hδ))

lemma binaryMix_entropy (A B:Matrix S S ℂ) (ha:A.PosSemidef) (hb:B.PosSemidef)
    (hta:A.trace=1) (htb:B.trace=1) (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1) :
    let H:=(1-δ)*spectralEntropy A ha.isHermitian+δ*spectralEntropy B hb.isHermitian
    H≤spectralEntropy (binaryMix A B δ) (binaryMix_psd A B ha hb δ hδ hδ1).isHermitian ∧
    spectralEntropy (binaryMix A B δ) (binaryMix_psd A B ha hb δ hδ hδ1).isHermitian≤
      entropy (binaryWeight δ)+H := by
  dsimp only
  let w:=binaryWeight δ
  let M:=binaryMatrix A B
  let hm:=binaryMatrix_psd A B ha hb
  have hw (i:Fin 2):0≤w i:=ite_nonneg (sub_nonneg.mpr hδ1) hδ
  have hs:∑ i,w i=1:=by simp [w,binaryWeight,Fin.sum_univ_two]
  have he : ∑ i,(w i:ℂ) • M i=binaryMix A B δ := by
    simp [w,M,binaryWeight,binaryMatrix,binaryMix,Fin.sum_univ_two,RCLike.real_smul_eq_coe_smul]
    change ((1-δ:ℝ):ℂ) • A = ((1:ℂ)-(δ:ℂ)) • A
    push_cast
    rfl
  let hp:(∑ i,(w i:ℂ) • M i).IsHermitian:=by rw [he]; exact (binaryMix_psd A B ha hb δ hδ hδ1).isHermitian
  have hlow:=ensemble_entropy_lower M hm w hw hs hp
  have hhigh:=ensemble_entropy_upper M (fun i=>(hm i).isHermitian) w hw
    (fun i=>(hm i).eigenvalues_nonneg) (binaryMatrix_trace A B hta htb) hp
  have hspec : spectralEntropy (∑ i,(w i:ℂ) • M i) hp =
    spectralEntropy (binaryMix A B δ) (binaryMix_psd A B ha hb δ hδ hδ1).isHermitian:=by
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly,he]
  rw [hspec] at hlow hhigh
  have he' : (∑ i,w i*spectralEntropy (M i) (hm i).isHermitian) =
      (1-δ)*spectralEntropy A ha.isHermitian+δ*spectralEntropy B hb.isHermitian := by
    simp [w,M,binaryWeight,binaryMatrix,Fin.sum_univ_two]
  rw [he'] at hlow hhigh
  exact ⟨hlow,hhigh⟩

/-- Shared-mass continuity for actual density matrices. Useful for
approximating arbitrary clock laws in total variation, by common
probability mass and normalized residual measures. -/
theorem commonMass_entropy (A B C:Matrix S S ℂ) (ha:A.PosSemidef) (hb:B.PosSemidef)
    (hc:C.PosSemidef) (hta:A.trace=1) (htb:B.trace=1) (htc:C.trace=1)
    (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1) :
    |spectralEntropy (binaryMix A B δ) (binaryMix_psd A B ha hb δ hδ hδ1).isHermitian-
      spectralEntropy (binaryMix A C δ) (binaryMix_psd A C ha hc δ hδ hδ1).isHermitian|≤
      entropy (binaryWeight δ)+δ*Real.log (Fintype.card S:ℝ) := by
  have hB:=binaryMix_entropy A B ha hb hta htb δ hδ hδ1
  have hC:=binaryMix_entropy A C ha hc hta htc δ hδ hδ1
  dsimp only at hB hC
  have hp (M:Matrix S S ℂ) (h:M.PosSemidef) (ht:M.trace=1) :
    0≤spectralEntropy M h.isHermitian ∧ spectralEntropy M h.isHermitian≤Real.log (Fintype.card S:ℝ) := by
    have hs:=eigenvalues_sum_one M h.isHermitian ht
    have hi (i:S) : h.isHermitian.eigenvalues i≤1:=by
      rw [←hs]
      exact Finset.single_le_sum (fun j _=>h.eigenvalues_nonneg j) (mem_univ i)
    exact ⟨entropy_nonneg _ h.eigenvalues_nonneg hi,entropy_le_log_card _ h.eigenvalues_nonneg hs⟩
  rw [abs_le]
  have hbnd:=hp B hb htb
  have hcnd:=hp C hc htc
  constructor <;> nlinarith [mul_nonneg hδ hbnd.1,mul_nonneg hδ hcnd.1,
    mul_le_mul_of_nonneg_left hbnd.2 hδ,mul_le_mul_of_nonneg_left hcnd.2 hδ,
    hB.1,hB.2,hC.1,hC.2]

#print axioms binaryMix_entropy
#print axioms commonMass_entropy
end FractalFiniteInfoEntropy
