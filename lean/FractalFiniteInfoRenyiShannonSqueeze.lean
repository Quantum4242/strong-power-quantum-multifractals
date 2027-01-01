import FractalFiniteInfoRenyiShannonBounds
import FractalFiniteInfoRenyiHighLimit
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped ComplexOrder Matrix ComplexConjugate BigOperators Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy FractalPurity FractalCesaro FractalOverlap
variable {S R I J:Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype R] [DecidableEq R] [Nonempty R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def rectangleWeight (a:S→ℂ) (b:R→ℂ) (f:S→I) (g:R→J) (x:J×I):ℝ :=
  partMass a f x.2*partMass b g x.1

lemma rectangleWeight_nonneg (a:S→ℂ) (b:R→ℂ) (f:S→I) (g:R→J) (x:J×I):
    0≤rectangleWeight a b f g x:=mul_nonneg (partMass_nonneg _ _ _) (partMass_nonneg _ _ _)
lemma rectangleWeight_sum (a:S→ℂ) (b:R→ℂ) (f:S→I) (g:R→J)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1):
    ∑ x,rectangleWeight a b f g x=1:=by
  unfold rectangleWeight
  rw [Fintype.sum_prod_type]
  simp_rw [←sum_mul,partMass_sum,ha,one_mul]
  rw [partMass_sum,hb]

def rectangleMass (a:S→ℂ) (b:R→ℂ) (f:S→I) (g:R→J) (P:J×I→Prop) [DecidablePred P]:ℝ :=
  ∑ x,if P x then rectangleWeight a b f g x else 0

theorem pureEntropy_weight_bounds (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t L U D:ℝ)
    (f:S→I) (g:R→J) (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hf:∀ i,0<partMass a f i) (hg:∀ j,0<partMass b g j)
    (Fast Slow:J×I→Prop) [DecidablePred Fast] [DecidablePred Slow]
    (hFast:∀ x,Fast x→L≤pureEntropy E F (partAmp a f x.2) (partAmp b g x.1) t)
    (hSlow:∀ x,Slow x→pureEntropy E F (partAmp a f x.2) (partAmp b g x.1) t≤D)
    (hAll:∀ x:J×I,pureEntropy E F (partAmp a f x.2) (partAmp b g x.1) t≤U):
    rectangleMass a b f g Fast*L≤pureEntropy E F a b t ∧
      pureEntropy E F a b t≤entropy (partMass a f)+entropy (partMass b g)+
        rectangleMass a b f g Slow*D+(1-rectangleMass a b f g Slow)*U:=by
  let w:=rectangleWeight a b f g
  let H:=fun x:J×I=>pureEntropy E F (partAmp a f x.2) (partAmp b g x.1) t
  have hH (x:J×I):0≤H x:=by
    let p:=(reduced_hermitian E F (partAmp a f x.2) (partAmp b g x.1) t).eigenvalues
    have hp:∀ i,0≤p i:=Matrix.eigenvalues_self_mul_conjTranspose_nonneg _
    have hsum:∑ i,p i=1:=pure_eigen_sum E F _ _ t (partAmp_norm a f _ (hf _)) (partAmp_norm b g _ (hg _))
    exact entropy_nonneg p hp (fun i=>hsum ▸ single_le_sum (fun j _=>hp j) (mem_univ i))
  have h:=pureEntropy_rectangles E F a b t f g ha hb hf hg
  dsimp only at h
  have he:∑ x,w x*H x=∑ j,∑ i,partMass a f i*partMass b g j*pureEntropy E F (partAmp a f i) (partAmp b g j) t:=by
    rw [Fintype.sum_prod_type]
    rfl
  rw [←he] at h
  have hL:rectangleMass a b f g Fast*L≤∑ x,w x*H x:=by
    unfold rectangleMass
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    split_ifs with hx
    · exact mul_le_mul_of_nonneg_left (hFast x hx) (rectangleWeight_nonneg _ _ _ _ _)
    · simp only [zero_mul]; exact mul_nonneg (rectangleWeight_nonneg _ _ _ _ _) (hH x)
  have hU:∑ x,w x*H x≤rectangleMass a b f g Slow*D+(1-rectangleMass a b f g Slow)*U:=by
    unfold rectangleMass
    rw [←rectangleWeight_sum a b f g ha hb,←sum_sub_distrib,sum_mul,sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    split_ifs with hx
    · simp only [sub_self,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (hSlow x hx) (rectangleWeight_nonneg _ _ _ _ _)
    · simp only [zero_mul,sub_zero,zero_add]
      exact mul_le_mul_of_nonneg_left (hAll x) (rectangleWeight_nonneg _ _ _ _ _)
  refine ⟨hL.trans h.1,h.2.trans ?_⟩
  linarith only [hU]
#print axioms pureEntropy_weight_bounds
end FractalFiniteInfoEntropy
