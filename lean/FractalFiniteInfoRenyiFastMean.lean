import FractalFiniteInfoRenyiPhysicalBins
import FractalFiniteInfoEntropyScale
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalPurity FractalCesaro
variable {S R I J:Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype R] [DecidableEq R] [Nonempty R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Zero-weight spectral coordinates do not restrict the phase kernel
bound; this eliminates artificial zero-padding constraints in actual
conditional fast rectangles. -/
theorem supported_purity_zero_kernel_bound (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (K:ℝ→ℂ) (η:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ i,Complex.normSq (b i)=1)
    (hη:0≤η) (hK0:K 0=1)
    (hK:∀ x:GapQuad S R,qGap E F x≠0→0<qMass a b x → ‖K (qGap E F x)‖≤η) :
    ‖(∑ x:GapQuad S R,(qMass a b x:ℂ)*K (qGap E F x))-
      ((collisionProb E a+collisionProb F b-collisionProb E a*collisionProb F b:ℝ):ℂ)‖ ≤ η := by
  rw [←zero_gap_mass E F a b ha hb,lawMass,Complex.ofReal_sum,←sum_sub_distrib]
  have hcast (x:GapQuad S R) : ((if qGap E F x=0 then qMass a b x else 0:ℝ):ℂ) =
      if qGap E F x=0 then (qMass a b x:ℂ) else 0 := by split_ifs <;> simp
  simp_rw [hcast]
  apply (norm_sum_le _ _).trans
  calc
    _≤∑ x:GapQuad S R,qMass a b x*η := by
      apply sum_le_sum
      intro x _
      by_cases h:qGap E F x=0
      · simp [h,hK0,mul_nonneg (qMass_nonneg _ _ _) hη]
      · rw [if_neg h,sub_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg (qMass_nonneg _ _ _)]
        by_cases hq:0<qMass a b x
        · exact mul_le_mul_of_nonneg_left (hK x h hq) hq.le
        · have hz:qMass a b x=0:=le_antisymm (not_lt.mp hq) (qMass_nonneg _ _ _)
          simp [hz]
    _=η := by rw [←sum_mul,qMass_sum a b ha hb,one_mul]

lemma collisionProb_injective (E:S→ℝ) (a:S→ℂ) (he:Function.Injective E):
    collisionProb E a=∑ i,Complex.normSq (a i)^2:=by
  unfold collisionProb
  simp_rw [he.eq_iff]
  simp [pow_two]

lemma part_collision_bound (E:S→ℝ) (a:S→ℂ) (f:S→I) (i:I) (hi:0<partMass a f i)
    (he:Function.Injective E):
    collisionProb E (partAmp a f i)≤(∑ k,Complex.normSq (a k)^2)/(partMass a f i)^2:=by
  rw [collisionProb_injective _ _ he]
  have h:=restrictedCollision_le (fun k=>Complex.normSq (a k)) (fun k=>f k=i) hi
  have heq:=partAmp_restrictedLaw a f i hi
  simpa only [←heq, show restrictedMass (fun k=>Complex.normSq (a k)) (fun k=>f k=i)=partMass a f i from rfl] using h

theorem fast_rectangle_mean_purity (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:S→ℝ) (F:R→ℝ) (X:S→ℝ) (Y:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (f:S→I) (g:R→J) (i:I) (j:J) (hi:0<partMass a f i) (hj:0<partMass b g j)
    (T scale z cA cB C m:ℝ) (hT:0<T) (hs:0≤scale) (hcA:0<cA) (hcB:0<cB) (hC:0≤C)
    (hE:Function.Injective E) (hF:Function.Injective F)
    (hlog:∀ x y,T* |E x| * |F y|=Real.exp (scale*(X x+Y y+z)))
    (hA:∀ x x',E x≠E x'→cA*max |E x| |E x'|≤ |E x-E x'|)
    (hB:∀ y y',F y≠F y'→cB*max |F y| |F y'|≤ |F y-F y'|)
    (hfast:∀ x y,f x=i → g y=j → m≤X x+Y y+z)
    (hk:∀ u,u≠0 → ‖timingChar ν u‖≤C/ |u|):
    (observedPurity ν E F (partAmp a f i) (partAmp b g j) T).re ≤
      (∑ x,Complex.normSq (a x)^2)/(partMass a f i)^2+
      (∑ y,Complex.normSq (b y)^2)/(partMass b g j)^2+
      C/(cA*cB*Real.exp (scale*m)) := by
  let a':=partAmp a f i
  let b':=partAmp b g j
  let η:=C/(cA*cB*Real.exp (scale*m))
  have hη:0≤η:=by dsimp [η]; positivity
  have hbnd (x:GapQuad S R) (hx:qGap E F x≠0) (hW:0<qMass a' b' x):
      ‖timingChar ν (T*qGap E F x)‖≤η:=by
    have hne:=not_or.mp (mt (zero_gap_iff E F x).mpr hx)
    have ha1:a' x.1.1≠0:=by intro h; simp [qMass,h] at hW
    have hb1:b' x.2.1≠0:=by intro h; simp [qMass,h] at hW
    have hxy:=hfast x.1.1 x.2.1 (partAmp_visible _ _ _ _ ha1) (partAmp_visible _ _ _ _ hb1)
    have he:Real.exp (scale*m)≤T* |E x.1.1| * |F x.2.1|:=by
      rw [hlog]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hs)
    have hg1:cA* |E x.1.1|≤ |E x.1.1-E x.1.2|:=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hcA.le).trans (hA _ _ hne.1)
    have hg2:cB* |F x.2.1|≤ |F x.2.1-F x.2.2|:=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hcB.le).trans (hB _ _ hne.2)
    have hh:cA*cB*Real.exp (scale*m)≤ |T*qGap E F x|:=by
      rw [abs_mul,abs_of_pos hT,qGap,abs_mul]
      calc
        _≤cA*cB*(T* |E x.1.1| * |F x.2.1|):=mul_le_mul_of_nonneg_left he (mul_nonneg hcA.le hcB.le)
        _=T*((cA* |E x.1.1|)*(cB* |F x.2.1|)):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul hg1 hg2 (by positivity) (abs_nonneg _)) hT.le
    exact (hk _ (mul_ne_zero hT.ne' hx)).trans (div_le_div_of_nonneg_left hC (by positivity) hh)
  have h:=supported_purity_zero_kernel_bound E F a' b' (fun u=>timingChar ν (T*u)) η
      (partAmp_norm _ _ _ hi) (partAmp_norm _ _ _ hj) hη (by rw [mul_zero,timingChar_zero]) hbnd
  rw [←observedPurity_quad] at h
  have hRe: |(observedPurity ν E F a' b' T).re -
      (collisionProb E a'+collisionProb F b'-collisionProb E a'*collisionProb F b')|≤η:=by
    simpa only [Complex.sub_re,Complex.ofReal_re] using (Complex.abs_re_le_norm _).trans h
  have hc1:=part_collision_bound E a f i hi hE
  have hc2:=part_collision_bound F b g j hj hF
  have hnn1:0≤collisionProb E a':=by rw [collisionProb_injective _ _ hE]; exact sum_nonneg fun _ _=>sq_nonneg _
  have hnn2:0≤collisionProb F b':=by rw [collisionProb_injective _ _ hF]; exact sum_nonneg fun _ _=>sq_nonneg _
  change _ ≤ _ + _+η
  linarith [le_abs_self ((observedPurity ν E F a' b' T).re -
      (collisionProb E a'+collisionProb F b'-collisionProb E a'*collisionProb F b')),
      show 0≤collisionProb E a'*collisionProb F b' from mul_nonneg hnn1 hnn2]
#print axioms supported_purity_zero_kernel_bound
#print axioms fast_rectangle_mean_purity
end FractalFiniteInfoEntropy
