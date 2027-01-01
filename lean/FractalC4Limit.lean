import FractalT3
import FractalC4SignedGrid

noncomputable section
open FractalFourierCube FractalSignedLattice FractalC4Gap FractalPhysical
open FractalLatticeMoment FractalT3 FractalProduct Finset Real Filter
open scoped Topology
namespace FractalC4Limit

def p : Fin 4 → ℝ := fun _ => 1/4
def a : Fin 4 → Label 1 := fun i => triLabel 3 (c4Lam i)

lemma mass : ∑ i, p i = 1 := by norm_num [p,Fin.sum_univ_succ]
lemma pos (i : Fin 4) : 0 < p i := by norm_num [p]

lemma pure_sign : ((1,0):Label 1) ∈ ratios p a := by
  apply AddSubgroup.subset_closure
  refine ⟨3,1,pos _,pos _,?_⟩
  apply Prod.ext
  · norm_num [a,triLabel,c4Lam]
  · funext j; norm_num [a,triLabel,c4Lam]

lemma full : Full p a := by
  have h : ((0,fun _ => 1):Label 1) ∈ ratios p a := by
    apply AddSubgroup.subset_closure
    refine ⟨0,1,pos _,pos _,?_⟩
    apply Prod.ext
    · norm_num [a,triLabel,c4Lam]
    · funext j; norm_num [a,triLabel,c4Lam]
  intro z
  refine ⟨0,?_⟩
  have he : (0,z) = z 0 • ((0,fun _ => 1):Label 1) := by
    apply Prod.ext
    · simp
    · funext j
      rw [Subsingleton.elim j 0]
      simp
  rw [he]
  exact AddSubgroup.zsmul_mem _ h _

lemma det : (covariance p a).det = 3/16 := by
  rw [Matrix.det_fin_one]
  norm_num [covariance,p,a,triLabel,c4Lam,coord,Matrix.sum_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ]

theorem grid_asymptotic :
    Tendsto (fun n : ℕ => √(3*π*n) * c4GridMoment n) atTop (𝓝 1) := by
  have ht : tau p a = 2 := by simp [tau,pure_sign]
  have h := ratio_one p a (fun i => (pos i).le) mass full
  refine h.congr fun n => ?_
  have hcol : signedCollision p a n = c4GridMoment n := by
    rw [c4GridMoment_collision]
    exact signedCollision_product p c4Lam a (rankOneHom 3 (by norm_num))
      (rankOneHom_injective 3 (by norm_num)) 1 one_ne_zero
      (fun i _ => by rw [one_mul]; exact triLabel_eval 3 (by norm_num) _ (c4_energy_tri i)) n
  rw [hcol,ht,det,pow_one]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  ring

open Classical in
theorem physical_grid {K : Type*} [Fintype K] (x : K → Fin 4) :
    Tendsto (returnAverage (1+CyclePilotMatrix.cycle4Adj) x)
      atTop (𝓝 (dephased c4Lam CyclePilotMatrix.basis4 x x)) :=
  C4_strong_cesaro x x

theorem physical_return (n : ℕ) (x : Fin n → Fin 4) :
    Tendsto (returnAverage (1+CyclePilotMatrix.cycle4Adj) x)
      atTop (𝓝 (c4GridMoment n : ℂ)) := by
  rw [←c4_dephased_grid n x]
  exact physical_grid x

#print axioms pure_sign
#print axioms full
#print axioms det
#print axioms grid_asymptotic
#print axioms physical_return
end FractalC4Limit
