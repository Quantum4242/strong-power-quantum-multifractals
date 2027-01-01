import FractalFiniteInfoRenyiFastMean
import FractalFiniteInfoRenyiShannonBounds
set_option maxHeartbeats 600000
noncomputable section
open Classical Finset
open scoped BigOperators
namespace FractalFiniteInfoEntropy
open FractalEntropyFinite FractalPairEntropy
variable {S:Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {I:Type*} [Fintype I] [DecidableEq I]

theorem restricted_renyi_upper (p:S→ℝ) (P:S→Prop) [DecidablePred P]
    (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (h:0<restrictedMass p P)
    (α:ℝ) (hα:0<α) (hlt:α<1):
    renyi (restrictedLaw p P) α ≤ renyi p α-α/(1-α)*Real.log (restrictedMass p P):=by
  have hb:moment (restrictedLaw p P) α≤moment p α/(restrictedMass p P)^α:=by
    unfold moment restrictedLaw
    simp_rw [Real.div_rpow (ite_nonneg (hp _) le_rfl) h.le,←sum_div]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg h.le _)
    apply sum_le_sum
    intro i _
    split_ifs <;> simp [Real.zero_rpow hα.ne',Real.rpow_nonneg (hp _) _]
  have hh:=Real.log_le_log (moment_pos _ (restrictedLaw_nonneg p P hp h) (restrictedLaw_sum p P h) α) hb
  rw [Real.log_div (moment_pos p hp hs α).ne' (Real.rpow_pos_of_pos h _).ne',Real.log_rpow h] at hh
  unfold renyi
  apply (div_le_iff₀ (sub_pos.mpr hlt)).2
  field_simp [(sub_pos.mpr hlt).ne']
  nlinarith

theorem conditional_shannon_upper (a:S→ℂ) (f:S→I) (i:I)
    (ha:∑ k,Complex.normSq (a k)=1) (hi:0<partMass a f i) :
    entropy (fun k=>Complex.normSq (partAmp a f i k))≤
      renyi (fun k=>Complex.normSq (a k)) (1/2)-Real.log (partMass a f i):=by
  have he:=partAmp_restrictedLaw a f i hi
  rw [he]
  have h:=restricted_renyi_upper (fun k=>Complex.normSq (a k)) (fun k=>f k=i)
    (fun _=>Complex.normSq_nonneg _) ha hi (1/2) (by norm_num) (by norm_num)
  have h' :=entropy_le_low_renyi (restrictedLaw (fun k=>Complex.normSq (a k)) (fun k=>f k=i))
    (restrictedLaw_nonneg _ _ (fun _=>Complex.normSq_nonneg _) hi) (restrictedLaw_sum _ _ hi)
      (1/2) (by norm_num) (by norm_num)
  exact h'.trans (by norm_num at h ⊢; exact h)
#print axioms conditional_shannon_upper
end FractalFiniteInfoEntropy
