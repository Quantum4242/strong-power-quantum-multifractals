import FractalTimeSlowEntropyActual
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Finset Filter
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalTimeGrouping
open FractalTimeCLT FractalEntropyFinite FractalEmpirical FractalIIDMoments
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem critical_slow_entropy_zero (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (hc:∀ n,0<c n) (he:∀ i,U x i≠0→E i≠0):
    Tendsto (fun n:ℕ=>entropy (fun y:Fin n→V=>Complex.normSq
      (coherentWord U x (criticalCut (fun i=>Complex.normSq (U x i)) E c s n) y))/(n:ℝ)) atTop (𝓝 0) := by
  let p:V→ℝ:=fun i=>Complex.normSq (U x i)
  let q:(n:ℕ)→(Fin n→V)→ℝ:=fun n y=>Complex.normSq (coherentWord U x (criticalCut p E c s n) y)
  let δ:=criticalRadius U x E c s
  have hq:∀ n y,0≤q n y:=fun n y=>Complex.normSq_nonneg _
  have hqs (n:ℕ):∑ y,q n y≤1:=by
    unfold q
    have heq:=coherentWord_mass U hU x (criticalCut p E c s n)
    have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
    rw [hf] at heq
    rw [heq]
    calc
      _≤∑ w:Fin n→V,prob p w:=sum_le_sum fun w _=>by
        by_cases h:criticalCut p E c s n w
        · rw [if_pos h]
        · rw [if_neg h]; exact prob_nonneg p (fun i=>Complex.normSq_nonneg (U x i)) w
      _=1:=by
        unfold prob
        rw [←Fintype.prod_sum (fun (_:Fin n) (i:V)=>p i)]
        simp [p,hu]
  have hδ (n:ℕ):0≤δ n:=by
    unfold δ criticalRadius radiusFrac
    positivity
  have hh:=critical_hamming U hU x E c s hu hv hc he
  have hm:Tendsto (fun n:ℕ=>(∑ y,q n y*mismatch (fun _=>x) y)/(n:ℝ)) atTop (𝓝 0) := by
    have ht:=hh.1.add hh.2
    simp only [add_zero] at ht
    apply squeeze_zero' _ _ ht
    · filter_upwards [] with n
      exact div_nonneg (sum_nonneg fun y _=>mul_nonneg (hq n y) (mismatch_nonneg _ _)) (Nat.cast_nonneg _)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact hamming_expected_fraction_bound n hn (fun _=>x) (q n) (hq n) (hqs n) (δ n) (hδ n)
  exact hamming_subprob_entropy_zero (fun n _=>x) q hq hqs hm

#print axioms critical_slow_entropy_zero
end FractalTimeGrouping
