import FractalSignedLattice
import FractalC4Gap
noncomputable section
open Finset Classical Filter
open scoped BigOperators ComplexConjugate Topology
namespace FractalSignedLattice
open FractalLatticeMoment FractalRankReturn FractalProduct FractalRowLimit
/-- The C4 pilot has exactly equal local spectral weights, independently
of the starting vertex. -/
theorem c4_ampCoeff_return (n:ℕ) (x a:Fin n→Fin 4) :
    FractalPhysical.ampCoeff CyclePilotMatrix.basis4 x x a =
      (wordWeight (fun _ : Fin 4 => (1/4:ℝ)) a : ℂ) := by
  unfold FractalPhysical.ampCoeff wordWeight
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i hi
  change CyclePilotMatrix.eigenBasis4 (x i) (a i) * CyclePilotMatrix.inverseBasis4 (a i) (x i)=_
  generalize x i=u
  generalize a i=v
  fin_cases u <;> fin_cases v <;> norm_num [CyclePilotMatrix.eigenBasis4,CyclePilotMatrix.inverseBasis4]

theorem c4_energy_tri (i:Fin 4):
    FractalC4Gap.c4Lam i=3∨FractalC4Gap.c4Lam i=1∨FractalC4Gap.c4Lam i= -1 := by
  fin_cases i <;> norm_num [FractalC4Gap.c4Lam]

def c4GridMoment (n:ℕ):ℝ :=
  (∑ g:Torus 1 (n+1),(Complex.normSq (signedWave (fun _:Fin 4=>(1/4:ℝ))
    (fun i=>triLabel 3 (FractalC4Gap.c4Lam i)) g))^n)/(2*(n+1:ℕ))

theorem c4GridMoment_collision (n:ℕ):
    c4GridMoment n =
    ∑ u:Fin n→Fin 4,∑ v:Fin n→Fin 4,
      if (∏ i,FractalC4Gap.c4Lam (u i))=(∏ i,FractalC4Gap.c4Lam (v i)) then
        wordWeight (fun _=>1/4) u*wordWeight (fun _=>1/4) v else 0 := by
  let p:Fin 4→ℝ:=fun _=>1/4
  let a:Fin 4→Label 1:=fun i=>triLabel 3 (FractalC4Gap.c4Lam i)
  have h:=signed_grid_diameter (m:=n+1) p a n 1
      (fun i j k=>triLabel_diameter 3 _ _ k) (by omega)
  simp only [pow_one] at h
  unfold c4GridMoment
  change (∑ g:Torus 1 (n+1),(Complex.normSq (signedWave p a g))^n)/(2*(n+1:ℕ))=_
  rw [h]
  push_cast
  have hdiv:2*((n:ℝ)+1)≠0:=by positivity
  rw [mul_div_cancel_left₀ _ hdiv]
  exact signedCollision_product p FractalC4Gap.c4Lam a (rankOneHom 3 (by norm_num))
      (rankOneHom_injective 3 (by norm_num)) 1 one_ne_zero (fun i _=>by rw [one_mul];exact triLabel_eval 3 (by norm_num) _ (c4_energy_tri i)) n

theorem c4_dephased_grid (n:ℕ) (x:Fin n→Fin 4) :
    FractalPhysical.dephased FractalC4Gap.c4Lam CyclePilotMatrix.basis4 x x =
      (c4GridMoment n:ℂ) := by
  rw [FractalPhysical.dephased,c4GridMoment_collision]
  simp_rw [c4_ampCoeff_return n x,Complex.conj_ofReal,←Complex.ofReal_mul]
  simp only [Complex.ofReal_sum,FractalPhysical.energy,apply_ite,Complex.ofReal_zero]
  congr 2
  · exact Subsingleton.elim _ _
  · funext u
    congr 2
    · exact Subsingleton.elim _ _

#print axioms c4_ampCoeff_return
#print axioms c4_energy_tri
#print axioms c4GridMoment_collision
#print axioms c4_dephased_grid
end FractalSignedLattice
