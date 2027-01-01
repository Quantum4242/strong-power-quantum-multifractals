import FractalSwitchClock

noncomputable section
open Finset Filter CyclePilotMatrix FractalPhysical FractalCesaro FractalSignedLattice
open FractalLatticeMoment FractalC4Limit FractalCharacteristicPeak
open scoped ComplexConjugate Topology
namespace FractalSwitch
variable {n : ℕ} {t : ℝ}
lemma selector_sum (e : ℝ) (f : Fin 4 → ℝ) :
    (∑ u : Word (n+1), (∏ i, f (u i)) * sel e u) =
    (∑ j, f j * (if flip j = e then 1 else 0)) * (∑ j, f j)^n := by
  rw [sum_prepend,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  have hp : ∑ u : Word n, ∏ i, f (u i) = (∑ j, f j)^n := by
    rw [←Fintype.prod_sum (fun _ : Fin n => f)]
    simp
  rw [←hp,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [Fin.prod_univ_succ]
  simp only [sel,prepend,Fin.cons_zero,Fin.cons_succ]
  ring

lemma sel_first (e : ℝ) :
    (∑ u : Word (n+1), D u * sel e u) =
      (∑ j, delta j * (if flip j = e then 1 else 0)) * 2^n := by
  rw [show (2:ℝ) = ∑ j, delta j by norm_num [Fin.sum_univ_succ,delta]]
  exact selector_sum e delta

lemma sel_second (e : ℝ) :
    (∑ u : Word (n+1), (D u * even u) * sel e u) =
      (∑ j, delta j * sign j * (if flip j = e then 1 else 0)) * (-2)^n := by
  have h := selector_sum (n:=n) e (fun i => delta i * sign i)
  rw [show (∑ i, delta i * sign i) = -2 by norm_num [Fin.sum_univ_succ,delta,sign]] at h
  simpa only [D,even,prod_mul_distrib] using h

lemma perpendicular (ht : Clock t) (a b : ℝ) :
    Complex.normSq ((a:ℂ) + phase 2 t * (b:ℂ)) = a^2 + b^2 := by
  rw [Complex.normSq_add,map_mul,ph_sq,Complex.normSq_ofReal,Complex.normSq_ofReal]
  simp [Complex.mul_re,phase_real,clock_cos.mp ht,sq]

theorem minus_witness (ht : Clock t) (x : Word (n+1)) :
    quantum (minus n) t x x =
      if (-1:ℝ)^(n+1) = 1 then 2*(1/4:ℝ)^(n+1) else 0 := by
  let c := (1/4:ℝ)^(n+1)
  let e := (-1:ℝ)^(n+1)
  have he (u : Word (n+1)) : ampCoeff basis4 x x u * phase (newEnergy (minus n) u) t =
      (c:ℂ) * phase (-1) t * (↑(D u * sel (-e) u) +
        phase 2 t * (↑(e * (D u * even u * sel e u)) : ℂ)) := by
    rw [c4_ampCoeff_return,minus_phase ht]
    change (w u : ℂ) * _ = _
    rw [w_const]
    unfold c e
    push_cast
    ring
  rw [physical_prob,probAt,amplitude]
  simp_rw [he]
  rw [←mul_sum,Finset.sum_add_distrib,←mul_sum,←Complex.ofReal_sum,←Complex.ofReal_sum,
    ←Finset.mul_sum,sel_first,sel_second,Complex.normSq_mul,Complex.normSq_mul,
    Complex.normSq_ofReal,ph_sq,perpendicular ht]
  change _ = if e = 1 then _ else _
  rcases (show e = 1 ∨ e = -1 from neg_one_pow_eq_or ℝ _) with h|h
  · rw [h]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    norm_num [delta,sign,flip,c]
    rw [mul_pow,mul_pow,show ((-2:ℝ)^n)^2 = (2^n:ℝ)^2 by rw [←pow_mul,Nat.mul_comm,pow_mul,neg_sq,←pow_mul,Nat.mul_comm,pow_mul]]
    rw [←pow_mul,Nat.mul_comm n,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    simp only [div_pow,one_pow,pow_succ]; field_simp; ring
  · rw [h]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    norm_num [delta,sign,flip,Fin.sum_univ_succ]

#print axioms selector_sum
#print axioms perpendicular
#print axioms minus_witness
end FractalSwitch
