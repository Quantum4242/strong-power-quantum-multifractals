import FractalFiniteInfoRenyiScalar
noncomputable section
open Classical Finset
open scoped BigOperators
namespace FractalFiniteInfoEntropy
open FractalEntropyFinite FractalPairEntropy
variable {S:Type*} [Fintype S]

theorem high_renyi_le_entropy (p:S→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (α:ℝ)
    (hα1:1<α): renyi p α≤entropy p:=by
  have hα:0<α:=by linarith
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
  apply (div_le_iff_of_neg (sub_neg.mpr hα1)).2
  linarith

#print axioms high_renyi_le_entropy
end FractalFiniteInfoEntropy
