import FractalFiniteInfoRenyiShannon
import FractalFiniteInfoEntropyTruncation
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy FractalPurity FractalCesaro
variable {S R:Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype R] [DecidableEq R] [Nonempty R]

lemma entropy_large_atom (p:S→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (i:S):
    entropy p≤2+(1-p i)*Real.log (Fintype.card S:ℝ):=by
  let q:=fun j=>if j=i then 0 else p j
  have hq:∀ j,0≤q j:=fun j=>by unfold q; split <;> simp [hp j]
  have hsum:∑ j,q j=∑ j∈univ.erase i,p j:=by
    rw [←add_sum_erase _ _ (mem_univ i)]
    have hq0:q i=0:=by simp [q]
    rw [hq0,zero_add]
    apply sum_congr rfl
    intro j hj
    simp [q,(mem_erase.mp hj).1]
  have hm:∑ j,q j=1-p i:=by
    rw [hsum,←hs]
    linarith [add_sum_erase (s:=univ) p (mem_univ i)]
  have hsum':entropy q=∑ j∈univ.erase i,Real.negMulLog (p j):=by
    unfold entropy
    rw [←add_sum_erase _ _ (mem_univ i)]
    have hq0:q i=0:=by simp [q]
    rw [hq0,Real.negMulLog_zero,zero_add]
    apply sum_congr rfl
    intro j hj
    simp [q,(mem_erase.mp hj).1]
  have he:entropy p=Real.negMulLog (p i)+entropy q:=by
    rw [hsum']
    unfold entropy
    exact (add_sum_erase (s:=univ) (fun j=>Real.negMulLog (p j)) (mem_univ i)).symm
  have h:=entropy_subprob_bound q hq
  rw [hm] at h
  rw [he]
  have hpos:0≤1-p i:=by
    rw [←hm]
    exact sum_nonneg fun j _=>hq j
  linarith [Real.negMulLog_le_one_sub_self (hp i),Real.negMulLog_le_one_sub_self hpos]

theorem pureEntropy_slow (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t δ:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hslow:∀ i j,a i≠0→b j≠0→|E i*F j*t|≤δ):
    pureEntropy E F a b t≤2+4*δ*Real.log (Fintype.card S:ℝ):=by
  let p:=(reduced_hermitian E F a b t).eigenvalues
  have hp:∀ i,0≤p i:=Matrix.eigenvalues_self_mul_conjTranspose_nonneg _
  have hs:∑ i,p i=1:=pure_eigen_sum E F a b t ha hb
  obtain ⟨i,hi⟩:=atom_ge_second_moment p hp hs
  have he:∑ i,p i^2=(purity E F a b t).re:=by
    simpa only [pureMoment,moment,Real.rpow_two] using pureMoment_two E F a b t
  rw [he] at hi
  have hL:=slow_purity_lower E F a b t δ ha hb hslow
  have hcard:0≤Real.log (Fintype.card S:ℝ):=Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  calc
    _ ≤ 2+(1-p i)*Real.log (Fintype.card S:ℝ) :=entropy_large_atom p hp hs i
    _ ≤ _:=by
      have hh:1-p i≤4*δ:=by linarith
      simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_right hh hcard) 2

#print axioms entropy_large_atom
#print axioms pureEntropy_slow
end FractalFiniteInfoEntropy
