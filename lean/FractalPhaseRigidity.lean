import FractalCesaro

/-! Exact finite-frequency rigidity. A constant-modulus finite exponential
sum cannot have two distinct active frequencies. Extract the maximal
frequency difference by the already certified Cesàro filter. -/
noncomputable section
open Finset Classical Filter
open scoped BigOperators Topology ComplexConjugate
namespace FractalPhaseRigidity
open FractalCesaro
variable {S:Type*} [Fintype S]

theorem phase_add (g h t:ℝ) : phase g t*phase h t=phase (g+h) t := by
  rw [phase,phase,phase,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem gap_filter (E:S→ℝ) (a:S→ℂ) (d:ℝ) :
    Tendsto (fun T:ℝ=>avg (fun t=>(Complex.normSq (amplitude E a t):ℂ)*phase (-d) t) T)
      atTop (𝓝 (∑ i,∑ j,if E i-E j=d then coeff a i j else 0)) := by
  have he (T:ℝ) : avg (fun t=>(Complex.normSq (amplitude E a t):ℂ)*phase (-d) t) T =
      ∑ i,∑ j,coeff a i j*avg (phase (E i-E j-d)) T := by
    unfold avg
    simp_rw [amplitude_sq,Finset.sum_mul,mul_assoc,phase_add,←sub_eq_add_neg]
    have hc (i j:S) : Continuous (fun t=>coeff a i j*phase (E i-E j-d) t) :=
      continuous_const.mul (continuous_phase _)
    rw [intervalIntegral.integral_finsetSum]
    · simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [intervalIntegral.integral_finsetSum]
      · simp only [Finset.mul_sum,intervalIntegral.integral_const_mul]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      · intro j hj
        exact (hc i j).intervalIntegrable _ _
    · intro i hi
      exact (continuous_finsetSum _ (fun j _=>hc i j)).intervalIntegrable _ _
  simp_rw [he]
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro j hj
  simpa [sub_eq_zero,mul_ite] using (filter_limit (E i-E j-d)).const_mul (coeff a i j)

theorem constant_gap_zero (E:S→ℝ) (a:S→ℂ) (c d:ℝ) (hd:d≠0)
    (h:∀ t,Complex.normSq (amplitude E a t)=c) :
    (∑ i,∑ j,if E i-E j=d then coeff a i j else 0)=0 := by
  have ht:=gap_filter E a d
  simp_rw [h] at ht
  have hs : (fun T:ℝ=>avg (fun t=>(c:ℂ)*phase (-d) t) T) =
      fun T:ℝ=>(c:ℂ)*avg (phase (-d)) T := by
    funext T
    unfold avg
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hs] at ht
  have hz := (filter_limit (-d)).const_mul (c:ℂ)
  simp [hd] at hz
  exact tendsto_nhds_unique ht hz

/-- The extreme nonzero gap survives with exactly one contributing pair.
The theorem only asks for extrema of the active support, not all levels. -/
theorem nonconstant_of_extremes (E:S→ℝ) (a:S→ℂ) (lo hi:S)
    (hlo:a lo≠0) (hhi:a hi≠0) (hlt:E lo<E hi)
    (hl:∀ i,a i≠0→E lo≤E i) (hh:∀ i,a i≠0→E i≤E hi)
    (hluniq:∀ i,a i≠0→E i=E lo→i=lo)
    (hhuniq:∀ i,a i≠0→E i=E hi→i=hi) (c:ℝ) :
    ∃ t,Complex.normSq (amplitude E a t)≠c := by
  by_contra! hc
  have hzero:=constant_gap_zero E a c (E hi-E lo) (by linarith) hc
  have he (i j:S) : (if E i-E j=E hi-E lo then coeff a i j else 0) =
      if i=hi ∧ j=lo then coeff a hi lo else 0 := by
    by_cases h:i=hi ∧ j=lo
    · rcases h with ⟨rfl,rfl⟩; simp
    · rw [if_neg h]
      by_cases h1:a i=0
      · simp [coeff,h1]
      by_cases h2:a j=0
      · simp [coeff,h2]
      by_cases hgap:E i-E j=E hi-E lo
      · exfalso
        exact h ⟨hhuniq i h1 (by linarith [hh i h1,hl j h2]),
          hluniq j h2 (by linarith [hh i h1,hl j h2])⟩
      · simp [hgap]
  simp_rw [he] at hzero
  have hs : (∑ i,∑ j,if i=hi ∧ j=lo then coeff a hi lo else 0)=coeff a hi lo := by
    classical
    simp [ite_and,Finset.sum_ite_eq',Finset.sum_ite_eq]
  rw [hs] at hzero
  exact (mul_ne_zero hhi ((map_ne_zero _).mpr hlo)) hzero

/-- On injectively labeled frequencies, any pair of distinct nonzero
coefficients rules out an everywhere constant modulus. -/
theorem nonconstant_of_two (E:S→ℝ) (a:S→ℂ) (hE:Function.Injective E)
    (i j:S) (hi:a i≠0) (hj:a j≠0) (hij:i≠j) (c:ℝ) :
    ∃ t,Complex.normSq (amplitude E a t)≠c := by
  classical
  let A:Finset S:=univ.filter fun i=>a i≠0
  have hAi:i∈A := by simp [A,hi]
  have hAj:j∈A := by simp [A,hj]
  obtain ⟨lo,hlo,hl⟩ := Finset.exists_min_image A E ⟨i,hAi⟩
  obtain ⟨hi,hhi,hh⟩ := Finset.exists_max_image A E ⟨i,hAi⟩
  have hmin (k:S) (hk:a k≠0) : E lo≤E k := hl k (by simp [A,hk])
  have hmax (k:S) (hk:a k≠0) : E k≤E hi := hh k (by simp [A,hk])
  have hlt : E lo<E hi := by
    by_contra! h
    have hEq : E i=E j := by linarith [hl i hAi,hl j hAj,hh i hAi,hh j hAj]
    exact hij (hE hEq)
  apply nonconstant_of_extremes E a lo hi (by simpa [A] using hlo)
    (by simpa [A] using hhi) hlt hmin hmax
    (fun k _ hk=>hE hk) (fun k _ hk=>hE hk)

#print axioms phase_add
#print axioms gap_filter
#print axioms constant_gap_zero
#print axioms nonconstant_of_extremes
#print axioms nonconstant_of_two
end FractalPhaseRigidity
