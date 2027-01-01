import FractalRatioLattice

noncomputable section
open FractalLaplace FractalSignedLattice FractalLatticeMoment
open MeasureTheory Finset Real Filter
open scoped Topology
namespace FractalFourierCube
variable {r : ℕ} {S : Type*} [Fintype S]

def Full (p : S → ℝ) (a : S → Label r) :=
  ∀ z : Fin r → ℤ, ∃ s, (s,z) ∈ ratios p a
def unsigned (a : S → Label r) (i : S) : Label r := (0,(a i).2)
open Classical in
def tau (p : S → ℝ) (a : S → Label r) : ℝ :=
  if ((1,0) : Label r) ∈ ratios p a then 2 else 1

omit [Fintype S] in
lemma axes_signed (p : S → ℝ) (a : S → Label r) (hf : Full p a)
    (ht : ((1,0):Label r) ∈ ratios p a) (j : Fin r) : axisLabel j ∈ ratios p a := by
  obtain ⟨s,hs⟩ := hf (Pi.single j 1)
  have h : (s,0) ∈ ratios p a := by
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) s with h|h
    · rw [h]; exact (ratios p a).zero_mem
    · rwa [h]
  simpa [axisLabel] using (ratios p a).sub_mem hs h

omit [Fintype S] in
lemma axes_unsigned (p : S → ℝ) (a : S → Label r) (hf : Full p a)
    (j : Fin r) : axisLabel j ∈ ratios p (unsigned a) := by
  have h (v : Label r) (hv : v ∈ ratios p a) : (0,v.2) ∈ ratios p (unsigned a) := by
    unfold ratios at hv
    induction hv using AddSubgroup.closure_induction with
    | mem u hu =>
      obtain ⟨i,k,hi,hk,rfl⟩ := hu
      exact AddSubgroup.subset_closure ⟨i,k,hi,hk,by simp [unsigned]⟩
    | zero => exact (ratios p (unsigned a)).zero_mem
    | add x y _ _ hx hy => simpa using (ratios p (unsigned a)).add_mem hx hy
    | neg x _ hx => simpa using (ratios p (unsigned a)).neg_mem hx
  obtain ⟨s,hs⟩ := hf (Pi.single j 1)
  exact h _ hs

/-- A nontrivial sign correlated with the free coordinates need not contribute torsion. -/
theorem drop_sign (p : S → ℝ) (a : S → Label r) (hp : ∀ i, 0 ≤ p i)
    (ht : ((1,0):Label r) ∉ ratios p a) (n : ℕ) :
    signedCollision p a n = signedCollision p (unsigned a) n := by
  have he (u : Fin n → S) : labelSum (unsigned a) u = (0,(labelSum a u).2) := by
    ext <;> simp [labelSum,unsigned,Prod.fst_sum,Prod.snd_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases hu : wordWeight p u = 0
  · simp [hu]
  by_cases hv : wordWeight p v = 0
  · simp [hv]
  have hm : labelSum a u - labelSum a v ∈ ratios p a := by
    unfold labelSum
    rw [←sum_sub_distrib]
    apply AddSubgroup.sum_mem
    intro i hi
    exact AddSubgroup.subset_closure ⟨u i,v i,
      lt_of_le_of_ne (hp _) (prod_ne_zero_iff.mp hu i hi).symm,
      lt_of_le_of_ne (hp _) (prod_ne_zero_iff.mp hv i hi).symm,rfl⟩
  have h : labelSum (unsigned a) u = labelSum (unsigned a) v ↔ labelSum a u = labelSum a v := by
    rw [he,he]
    constructor
    · intro e
      have hz : (labelSum a u - labelSum a v).2 = 0 := sub_eq_zero.mpr (by simpa using e)
      rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide)
        (labelSum a u - labelSum a v).1 with hh|hh
      · exact sub_eq_zero.mp (Prod.ext hh hz)
      · exact (ht ((show labelSum a u - labelSum a v = (1,0) from Prod.ext hh hz) ▸ hm)).elim
    · intro e; rw [e]
  simp [h]

lemma constant_eq (d t : ℝ) (hd : 0 < d) (ht : 0 < t) (r : ℕ) :
    ((√π)^r / √d) / (t * (2*π)^r) = 1 / (t * (2*√π)^r * √d) := by
  have hh : (2*π)^r = (2*√π)^r * (√π)^r := by
    rw [←mul_pow,mul_assoc,Real.mul_self_sqrt pi_pos.le]
  rw [hh]
  field_simp

/-- Exact lattice local limit, with no independence or full sign assumption. -/
theorem local_limit (p : S → ℝ) (a : S → Label r) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hf : Full p a) :
    Tendsto (fun n : ℕ => √(n:ℝ)^r * signedCollision p a n) atTop
      (𝓝 (1 / (tau p a * (2*√π)^r * √(covariance p a).det))) := by
  classical
  have hd : 0 < (covariance p a).det :=
    (cov_pos p (unsigned a) hp (axes_unsigned p a hf)).det_pos
  have ht : 0 < tau p a := by unfold tau; split <;> norm_num
  rw [←constant_eq _ _ hd ht]
  unfold tau
  split
  next h =>
    have hl := ((principal p a hp hs (axes_signed p a hf h)).add
      (secondary p a hp hs h)).div_const (2*(2*π)^r)
    rw [add_zero] at hl
    refine hl.congr (fun n => ?_)
    rw [←mul_add,inversion]
    field_simp
  next h =>
    have hsame (n : ℕ) : moment p (unsigned a) 1 n = moment p (unsigned a) 0 n := by
      simp [moment,kernel,wave,char,unsigned]
    have hl := (principal p (unsigned a) hp hs (axes_unsigned p a hf)).div_const (1*(2*π)^r)
    refine hl.congr (fun n => ?_)
    rw [drop_sign p a hp h]
    have hi := inversion p (unsigned a) n
    rw [hsame] at hi
    rw [show moment p (unsigned a) 0 n = (2*π)^r*signedCollision p (unsigned a) n by linarith]
    field_simp

#print axioms axes_signed
#print axioms axes_unsigned
#print axioms drop_sign
#print axioms local_limit
end FractalFourierCube
