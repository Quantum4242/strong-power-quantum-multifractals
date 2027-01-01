import FractalFiniteInfoRenyiScalar
import FractalLatticeEntropy
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset
open scoped BigOperators
namespace FractalFiniteInfoEntropy
open FractalEntropyFinite FractalPairEntropy FractalLatticeEntropy FractalInformationBounds
variable {S:Type*} [Fintype S] [Nonempty S]

/-- Finite exponential-moment Rényi bound: a Laplace reference density
and scalar Jensen replace any appeal to a Gaussian local limit theorem. -/
theorem renyi_exponential_cost (p c:S→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (α:ℝ) (hα:0<α) (hα1:α<1) :
    renyi p α≤Real.log (partition (fun i=>α/(1-α)*c i))+
      α/(1-α)*Real.log (∑ i,p i*Real.exp (c i)) := by
  let β:=α/(1-α)
  let Z:=partition (fun i=>β*c i)
  let q:=fun i=>Real.exp (-(β*c i))/Z
  let M:=∑ i,p i*Real.exp (c i)
  have hZ:0<Z:=partition_pos _
  have hq (i:S):0<q i:=div_pos (Real.exp_pos _) hZ
  have hqs:∑ i,q i=1:=by
    unfold q
    rw [←sum_div]
    exact div_self hZ.ne'
  have hM:0<M:=by
    have h:∃ i,0<p i:=by
      by_contra! h
      have hz:∀ i,p i=0:=fun i=>le_antisymm (h i) (hp i)
      simp [hz] at hs
    obtain ⟨i,hi⟩:=h
    exact (mul_pos hi (Real.exp_pos _)).trans_le
      (single_le_sum (fun j _=>mul_nonneg (hp j) (Real.exp_pos _).le) (mem_univ i))
  let x:=fun i=>p i*Real.exp (c i)/q i
  have hx (i:S):0≤x i:=div_nonneg (mul_nonneg (hp i) (Real.exp_pos _).le) (hq i).le
  have hJ:∑ i,q i*(x i)^α≤(∑ i,q i*x i)^α:=
    (Real.concaveOn_rpow hα.le hα1.le).le_map_sum (fun i _=>(hq i).le) hqs (fun i _=>hx i)
  have hR:∑ i,q i*x i=M:=by
    apply sum_congr rfl
    intro i _
    unfold x
    field_simp [(hq i).ne']
  have hL (i:S):q i*(x i)^α*Z^(1-α)=(p i)^α:=by
    by_cases hpi:p i=0
    · simp [x,hpi,Real.zero_rpow hα.ne']
    · have hp0:0<p i:=lt_of_le_of_ne (hp i) (Ne.symm hpi)
      have hx0:0<x i:=div_pos (mul_pos hp0 (Real.exp_pos _)) (hq i)
      have he:Real.log (q i)=-(β*c i)-Real.log Z:=by
        unfold q
        rw [Real.log_div (Real.exp_pos _).ne' hZ.ne',Real.log_exp]
      have hxlog:Real.log (x i)=Real.log (p i)+c i-Real.log (q i):=by
        unfold x
        rw [Real.log_div (mul_pos hp0 (Real.exp_pos _)).ne' (hq i).ne',
          Real.log_mul hp0.ne' (Real.exp_pos _).ne',Real.log_exp]
      calc
        _ = Real.exp (Real.log (q i)+Real.log (x i)*α+Real.log Z*(1-α)):=by
          rw [Real.exp_add,Real.exp_add,Real.exp_log (hq i),←Real.rpow_def_of_pos hx0,←Real.rpow_def_of_pos hZ]
        _ = Real.exp (Real.log (p i)*α):=by
          congr 1
          rw [hxlog,he]
          unfold β
          field_simp [(sub_pos.mpr hα1).ne']
          ring
        _ = _ := (Real.rpow_def_of_pos hp0 α).symm
  have ht:moment p α≤M^α*Z^(1-α):=by
    rw [hR] at hJ
    have hh:=mul_le_mul_of_nonneg_right hJ (Real.rpow_nonneg hZ.le (1-α))
    rw [sum_mul] at hh
    simpa only [hL,moment] using hh
  have hl:=Real.log_le_log (moment_pos p hp hs α) ht
  rw [Real.log_mul (Real.rpow_pos_of_pos hM _).ne' (Real.rpow_pos_of_pos hZ _).ne',
    Real.log_rpow hM,Real.log_rpow hZ] at hl
  unfold renyi
  change Real.log (moment p α)/(1-α)≤Real.log Z+β*Real.log M
  apply (div_le_iff₀ (sub_pos.mpr hα1)).2
  unfold β
  field_simp [(sub_pos.mpr hα1).ne']
  nlinarith

#print axioms renyi_exponential_cost
end FractalFiniteInfoEntropy
