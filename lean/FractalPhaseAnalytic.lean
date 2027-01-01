import FractalPhysicalLimit
import FractalNoAtom
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Actual position probabilities along the magnitude-log character flow
are real analytic. The no-flat-atom problem is reduced to finding a
single nonconstant coordinate witness on each orbit, not to measuring
an arbitrary multidimensional zero set. -/
noncomputable section
open Finset Classical Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
namespace FractalPhaseAnalytic
open FractalHaar FractalHaarPhysical FractalBridge FractalSpectral FractalPhysicalLimit FractalNoAtom
open FractalMixtureLimit
variable {V:Type*} [Fintype V] [DecidableEq V]

def magShift (lam:V→ℝ) (t:ℝ) : space lam :=
  (1,⟨magPhase lam t,magPhase_rel lam t⟩)

/-- Holomorphic extension of the local complex amplitude as a function of
the one real shift parameter. -/
def orbitAmp (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (g:space lam) (x y:V) (z:ℂ) : ℂ :=
  ∑ a, if lam a≠0 then baseCoeff U x y a*
    (Complex.exp (z*(Real.log (lam a):ℂ)*Complex.I)*(g.2.1 a:ℂ)) else 0

theorem orbitAmp_eq (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (g:space lam) (x y:V) (t:ℝ) :
    localReadout lam U (magShift lam t*g) x y=orbitAmp lam U g x y t := by
  unfold localReadout orbitAmp
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz:lam a=0
  · simp [hz]
  · simp only [if_pos hz]
    change baseCoeff U x y a * (↑(Circle.exp (t*Real.log (lam a))*g.2.1 a):ℂ)=_
    rw [Circle.coe_mul,Circle.coe_exp,Complex.ofReal_mul]

theorem orbitAmp_analytic (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (g:space lam) (x y:V) (z:ℂ) :
    AnalyticAt ℂ (orbitAmp lam U g x y) z := by
  unfold orbitAmp
  apply Finset.analyticAt_fun_sum
  intro a ha
  by_cases hz:lam a=0
  · have h : AnalyticAt ℂ (fun _:ℂ=>(0:ℂ)) z := analyticAt_const
    simpa [hz] using h
  · simp only [if_pos hz]
    fun_prop

theorem position_orbit_analytic (B:Matrix V V ℂ) (hB:B.IsHermitian) (g:space hB.eigenvalues)
    (x y:V) (u:V→ℝ) :
    AnalyticOnNhd ℝ (fun t=>positionLaw B hB x (magShift hB.eigenvalues t*g) y-u y) univ := by
  intro t ht
  have hA:=orbitAmp_analytic hB.eigenvalues (specBasis B hB) g x y (t:ℂ)
  have hr:=hA.re_ofReal
  have hi:=hA.im_ofReal
  have hfun : (fun t:ℝ=>positionLaw B hB x (magShift hB.eigenvalues t*g) y-u y) =
      fun t:ℝ=> (orbitAmp hB.eigenvalues (specBasis B hB) g x y (t:ℂ)).re *
           (orbitAmp hB.eigenvalues (specBasis B hB) g x y (t:ℂ)).re +
           (orbitAmp hB.eigenvalues (specBasis B hB) g x y (t:ℂ)).im *
           (orbitAmp hB.eigenvalues (specBasis B hB) g x y (t:ℂ)).im - u y := by
    funext t
    rw [positionLaw,orbitAmp_eq,Complex.normSq_apply]
  rw [hfun]
  exact ((hr.mul hr).add (hi.mul hi)).sub analyticAt_const

/-- All remaining work on absence of a flat atom is a spectral witness:
every orbit of the magnitude-log flow must contain a nonflat position.
This lemma uses actual readouts and proves the analytic/measure part. -/
theorem position_flat_null (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (u:V→ℝ)
    (hw:∀ g:space hB.eigenvalues,∃ y t,
      positionLaw B hB x (magShift hB.eigenvalues t*g) y≠u y) :
    μ hB.eigenvalues {g|positionLaw B hB x g=u}=0 := by
  let E : Set (space hB.eigenvalues) := {g|positionLaw B hB x g=u}
  have he : E=⋂ y:V,{g|positionLaw B hB x g y=u y} := by
    ext g
    simp [E,funext_iff]
  have hE : MeasurableSet E := by
    rw [he]
    exact MeasurableSet.iInter (fun y=>measurableSet_eq_fun (positionLaw_measurable B hB x y) measurable_const)
  apply analytic_orbits_null (μ hB.eigenvalues) E hE (magShift hB.eigenvalues)
  intro g
  obtain ⟨y,t,ht⟩ := hw g
  refine ⟨fun t=>positionLaw B hB x (magShift hB.eigenvalues t*g) y-u y,
    position_orbit_analytic B hB g x y u,⟨t,sub_ne_zero.mpr ht⟩,?_⟩
  intro s hs
  have h : positionLaw B hB x (magShift hB.eigenvalues s*g)=u := hs
  exact sub_eq_zero.mpr (congrFun h y)

#print axioms orbitAmp_eq
#print axioms orbitAmp_analytic
#print axioms position_orbit_analytic
#print axioms position_flat_null
end FractalPhaseAnalytic
