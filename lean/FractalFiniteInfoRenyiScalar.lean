import FractalFiniteInfoEntropyRenyi
set_option maxHeartbeats 600000
noncomputable section
open Classical Finset
open scoped BigOperators
namespace FractalFiniteInfoEntropy
open FractalEntropyFinite FractalPairEntropy
variable {S:Type*} [Fintype S]

lemma renyi_nonneg (p:S→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (α:ℝ) (hα:0<α) (hα1:α≠1) :
    0≤renyi p α:=by
  have hp1 (i:S):p i≤1:=hs ▸ single_le_sum (fun j _=>hp j) (mem_univ i)
  unfold renyi
  rcases lt_or_gt_of_ne hα1 with hlt|hgt
  · apply div_nonneg _ (by linarith)
    apply Real.log_nonneg
    unfold moment
    calc
      1 = ∑ i,p i:=hs.symm
      _ ≤ _ :=sum_le_sum fun i _=>by
        simpa using Real.rpow_le_rpow_of_exponent_ge' (hp i) (hp1 i) hα.le hlt.le
  · apply div_nonneg_iff.mpr
    right
    refine ⟨?_,by linarith⟩
    apply Real.log_nonpos (moment_pos p hp hs α).le
    unfold moment
    calc
      _ ≤ ∑ i,p i:=sum_le_sum fun i _=>by
        simpa using Real.rpow_le_rpow_of_exponent_ge' (hp i) (hp1 i) (by norm_num: (0:ℝ)≤1) hgt.le
      _=1:=hs

theorem entropy_le_low_renyi (p:S→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (α:ℝ)
    (hα:0<α) (hα1:α<1): entropy p≤renyi p α:=by
  let s:=univ.filter fun i=>0<p i
  have hs':∑ i∈s,p i=1:=by
    unfold s
    rw [sum_filter]
    simpa only [show ∀ i,(if 0<p i then p i else 0)=p i from fun i=>by split <;> linarith [hp i]] using hs
  have hlog:=strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t:=s) (p:=fun i=>p i^(α-1))
    (fun i _=>hp i) hs' (fun i hi=>Real.rpow_pos_of_pos ((mem_filter.mp hi).2) (α-1))
  have he1:∑ i∈s,p i • (p i)^(α-1)=moment p α:=by
    unfold moment s
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    simp only [smul_eq_mul]
    split <;> rename_i hi
    · calc
        p i*p i^(α-1) = p i^(1:ℝ)*p i^(α-1):=by rw [Real.rpow_one]
        _ = p i^α:=by rw [←Real.rpow_add hi]; congr 1; ring
    · have hz:p i=0:=by linarith [hp i]
      simp [hz,Real.zero_rpow hα.ne']
  have he2:∑ i∈s,p i • Real.log ((p i)^(α-1))=(1-α)*entropy p:=by
    unfold s entropy
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [smul_eq_mul,Real.negMulLog_def]
    split <;> rename_i hi
    · rw [Real.log_rpow hi]; ring
    · have hz:p i=0:=by linarith [hp i]
      simp [hz]
  rw [he1,he2] at hlog
  unfold renyi
  apply (le_div_iff₀ (sub_pos.mpr hα1)).2
  linarith

#print axioms renyi_nonneg
#print axioms entropy_le_low_renyi
end FractalFiniteInfoEntropy
