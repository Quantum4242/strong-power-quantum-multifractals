import FractalDensitySpectrum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Shannon information bounds for actual energy-group distributions.
The lower bound uses the collision probability; the upper bound uses
a normalized reference law and an arbitrary nonnegative cost. -/
noncomputable section
open Finset Classical
open scoped BigOperators
namespace FractalInformationBounds
open FractalEntropyFinite
variable {W:Type*} [Fintype W]

def collision (p:W→ℝ) : ℝ := ∑ i,p i^2

theorem collision_pos (p:W→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) :
    0<collision p := by
  have hnon:0≤collision p:=sum_nonneg fun i _=>sq_nonneg _
  rcases lt_or_eq_of_le hnon with h|h
  · exact h
  · have hz:∀ i,p i=0:=by
      intro i
      have h0: p i^2=0:=(sum_eq_zero_iff_of_nonneg (fun j _=>sq_nonneg (p j))).mp h.symm i (mem_univ i)
      exact mul_self_eq_zero.mp (by simpa [pow_two] using h0)
    simp [hz] at hs

/-- Shannon entropy dominates the second-order Rényi entropy. No
positivity of individual masses is required. -/
theorem collision_entropy_lower (p:W→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) :
    -Real.log (collision p)≤entropy p := by
  let c:=collision p
  have hc:0<c:=collision_pos p hp hs
  have h (i:W) : p i*Real.log (p i)-p i*Real.log c ≤ p i^2/c-p i := by
    rcases eq_or_lt_of_le (hp i) with hi|hi
    · simp [←hi]
    · have hh:=Real.log_le_sub_one_of_pos (div_pos hi hc)
      rw [Real.log_div hi.ne' hc.ne'] at hh
      have hg:=mul_le_mul_of_nonneg_left hh (hp i)
      calc
        _=p i*(Real.log (p i)-Real.log c):=by ring
        _≤p i*(p i/c-1):=hg
        _=_:=by ring
  have hh:=sum_le_sum (s:=univ) (fun i _=>h i)
  rw [sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_div,hs,one_mul] at hh
  change _ ≤ c/c-1 at hh
  rw [div_self hc.ne',sub_self] at hh
  unfold entropy
  simp only [Real.negMulLog_def,neg_mul,Finset.sum_neg_distrib]
  change -Real.log c ≤ -(∑ i,p i*Real.log (p i))
  linarith

/-- Gibbs upper bound using an arbitrary positive reference law. -/
theorem reference_entropy_upper (p q:W→ℝ) (hp:∀ i,0≤p i) (hq:∀ i,0<q i)
    (hs:∑ i,p i=1) (ht:∑ i,q i=1) :
    entropy p ≤ -(∑ i,p i*Real.log (q i)) := by
  have h (i:W):p i*Real.log (q i)-p i*Real.log (p i)≤q i-p i:=by
    rcases eq_or_lt_of_le (hp i) with hi|hi
    · simp [←hi,hq i |>.le]
    · have hh:=Real.log_le_sub_one_of_pos (div_pos (hq i) hi)
      rw [Real.log_div (hq i).ne' hi.ne'] at hh
      have hg:=mul_le_mul_of_nonneg_left hh (hp i)
      calc
        _=p i*(Real.log (q i)-Real.log (p i)):=by ring
        _≤p i*(q i/p i-1):=hg
        _=_:=by field_simp
  have hh:=sum_le_sum (s:=univ) (fun i _=>h i)
  rw [sum_sub_distrib,sum_sub_distrib,hs,ht,sub_self] at hh
  unfold entropy
  simp only [Real.negMulLog_def,neg_mul,sum_neg_distrib]
  linarith

def partition (cost:W→ℝ) : ℝ := ∑ i,Real.exp (-cost i)

theorem partition_pos [Nonempty W] (cost:W→ℝ) : 0<partition cost :=
  sum_pos (fun i _=>Real.exp_pos _) univ_nonempty

/-- Entropy is bounded by log partition function plus mean cost.
The positive Gibbs reference is constructed rather than assumed. -/
theorem entropy_le_log_partition [Nonempty W] (p cost:W→ℝ)
    (hp:∀ i,0≤p i) (hs:∑ i,p i=1) :
    entropy p ≤ Real.log (partition cost)+∑ i,p i*cost i := by
  let Z:=partition cost
  have hZ:0<Z:=partition_pos cost
  let q:W→ℝ:=fun i=>Real.exp (-cost i)/Z
  have hq:∀ i,0<q i:=fun i=>div_pos (Real.exp_pos _) hZ
  have ht:∑ i,q i=1:=by unfold q; rw [←sum_div]; change Z/Z=1; exact div_self hZ.ne'
  have hlog (i:W):Real.log (q i)= -cost i-Real.log Z:=by
    unfold q
    rw [Real.log_div (Real.exp_ne_zero _) hZ.ne',Real.log_exp]
  have hh:=reference_entropy_upper p q hp hq hs ht
  simp_rw [hlog,mul_sub,mul_neg,sum_sub_distrib,sum_neg_distrib,←sum_mul,hs,one_mul] at hh
  linarith

section Energy
open FractalDensitySpectrum
variable {S L:Type*} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]

theorem groupMass_nonneg (E:S→L) (a:S→ℂ) (k:L) :
    0≤groupMass E a k:= by
  unfold groupMass
  exact sum_nonneg fun i _=>by split_ifs <;> simp [Complex.normSq_nonneg]

theorem groupMass_sum (E:S→L) (a:S→ℂ) :
    ∑ k,groupMass E a k=∑ i,Complex.normSq (a i) := by
  unfold groupMass
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp

theorem actual_dephased_entropy_bounds [Nonempty L] (E:S→L) (a:S→ℂ)
    (ha:∑ i,Complex.normSq (a i)=1) (cost:L→ℝ) :
    -Real.log (collision (groupMass E a)) ≤
      spectralEntropy (dephaseDensity E a) (density_hermitian E a) ∧
      spectralEntropy (dephaseDensity E a) (density_hermitian E a) ≤
        Real.log (partition cost)+∑ k,groupMass E a k*cost k := by
  rw [dephase_entropy]
  have hs:∑ k,groupMass E a k=1:=(groupMass_sum E a).trans ha
  exact ⟨collision_entropy_lower _ (groupMass_nonneg E a) hs,
    entropy_le_log_partition _ _ (groupMass_nonneg E a) hs⟩
end Energy

#print axioms collision_pos
#print axioms collision_entropy_lower
#print axioms reference_entropy_upper
#print axioms partition_pos
#print axioms entropy_le_log_partition
#print axioms groupMass_nonneg
#print axioms groupMass_sum
#print axioms actual_dephased_entropy_bounds
end FractalInformationBounds
