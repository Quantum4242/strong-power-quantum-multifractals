import FractalMatching

noncomputable section
open Finset Real Filter FractalCesaro FractalCharacteristicPeak FractalC4Gap
open scoped ComplexConjugate Topology
namespace FractalSwitch
variable {n : ℕ} {t : ℝ}

def Clock (t : ℝ) := phase 4 t = -1

lemma ph_add (a b t : ℝ) : phase (a+b) t = phase a t * phase b t := by
  simp [phase,mul_add,add_mul,Complex.exp_add]
lemma ph_neg (a t : ℝ) : phase (-a) t = conj (phase a t) := by
  simp [phase,←Complex.exp_conj]
lemma ph_sq (a t : ℝ) : Complex.normSq (phase a t) = 1 := by
  rw [Complex.normSq_eq_norm_sq,phase_norm,one_pow]

theorem clock_cos : Clock t ↔ cos (2*t) = 0 := by
  have h : Complex.normSq (phase 4 t + 1) = 4*cos (2*t)^2 := by
    rw [Complex.normSq_add,ph_sq,map_one,map_one,mul_one,phase_real,
      show 4*t = 2*(2*t) by ring,cos_two_mul]
    ring
  rw [←show Complex.normSq (phase 4 t + 1) = 0 ↔ Clock t by
    rw [Complex.normSq_eq_zero,Clock,eq_neg_iff_add_eq_zero]]
  rw [h,mul_eq_zero,sq_eq_zero_iff]
  norm_num

theorem clock_times : Clock t ↔ ∃ k : ℤ, t = (2*k+1)*π/4 := by
  rw [clock_cos,Real.cos_eq_zero_iff]
  exact exists_congr fun k => by constructor <;> intro h <;> linarith

lemma four_odd (ht : Clock t) (u : Word n) : phase (4*q u) t = -1 := by
  induction n with
  | zero => simpa [q,FractalPhysical.energy] using (show phase 4 t = -1 from ht)
  | succ n ih =>
    obtain ⟨⟨i,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 4)).surjective u
    change phase (4*q (prepend i v)) t = -1
    rw [prep_q]
    rcases FractalSignedLattice.c4_energy_tri i with h|h|h
    · rw [h,show 4*(3*q v) = 4*q v+4*q v+4*q v by ring,ph_add,ph_add,ih]
      norm_num
    · rw [h,one_mul,ih]
    · rw [h,neg_one_mul,mul_neg,ph_neg,ih]; simp

def delta (i : Fin 4) : ℝ := if i = 0 then -1 else 1
def D (u : Word n) : ℝ := ∏ i, delta (u i)

theorem quarter_factor (ht : Clock t) (u : Word n) :
    phase (q u) t = (D u : ℂ) * phase ((-1:ℝ)^n * even u) t := by
  induction n with
  | zero => simp [q,FractalPhysical.energy,D,even]
  | succ n ih =>
    obtain ⟨⟨i,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin 4)).surjective u
    change phase (q (prepend i v)) t =
      (D (prepend i v):ℂ)*phase ((-1:ℝ)^(n+1)*even (prepend i v)) t
    have hD : D (prepend i v) = delta i * D v := by simp [D,prepend,Fin.prod_univ_succ]
    have hE : even (prepend i v) = sign i * even v := by simp [even,prepend,Fin.prod_univ_succ]
    rw [prep_q,hD,hE,pow_succ]
    fin_cases i <;> norm_num [delta,sign,c4Lam]
    · rw [show 3*q v = 4*q v + -(q v) by ring,ph_add,four_odd ht,ph_neg,ih]
      simp [ph_neg]
    · exact ih v
    · exact ih v
    · rw [ph_neg,ih]; simp [ph_neg]

lemma signed_two (ht : Clock t) (x : ℝ) (hx : |x| = 1) :
    phase (2*x) t = (x:ℂ) * phase 2 t := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hx with h|h
  · simp [h]
  rw [h,show (2:ℝ)* -1 = 2 + -4 by norm_num,ph_add,ph_neg,show phase 4 t = -1 from ht]
  simp

lemma reduced_phase (ht : Clock t) (u : Word n) (s : ℝ) :
    phase (q u-1+s) t = phase (-1) t * (D u:ℂ) * phase ((-1:ℝ)^n*even u+s) t := by
  rw [sub_eq_add_neg,ph_add,ph_add,quarter_factor ht,ph_add]
  ring

lemma plus_phase (ht : Clock t) (u : Word n) :
    phase (newEnergy (plus n) u) t =
    if (-1:ℝ)^n = 1 then phase (-1) t * phase 2 t * (D u*even u:ℝ)
    else phase (-1) t * (D u:ℂ) := by
  rw [newEnergy,sign_plus]
  change phase (q u-1+even u) t = _
  rw [reduced_phase ht]
  rcases neg_one_pow_eq_or ℝ n with h|h
  · rw [ite_eq_left h,h,one_mul,←two_mul,signed_two ht _ (even_abs _)]
    push_cast; ring
  · rw [ite_eq_right (by rw [h];norm_num),h,neg_one_mul,neg_add_cancel]
    simp [phase]

#print axioms clock_times
#print axioms four_odd
#print axioms quarter_factor
#print axioms plus_phase
end FractalSwitch
