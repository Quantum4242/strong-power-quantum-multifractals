import FractalC4Relative
import FractalHaarPhysical
import FractalEntropyFinite
import Mathlib.MeasureTheory.Group.Circle

/-! Exact compact phase law for the physical four-cycle strong-power
Cesàro probabilities. The two sign sectors each use normalized Haar
probability on the unit circle. -/
noncomputable section
open Classical Finset Polynomial MeasureTheory CyclePilotMatrix FractalSwitch
open scoped BigOperators ComplexConjugate Topology ENNReal
set_option maxHeartbeats 500000
namespace FractalLatent

def circleLaw : Measure Circle :=
  Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ :
    TopologicalSpace.PositiveCompacts Circle)

instance : IsProbabilityMeasure circleLaw := ⟨by unfold circleLaw; exact Measure.haarMeasure_self⟩
instance : circleLaw.IsMulLeftInvariant := by unfold circleLaw; infer_instance

lemma circle_pow_sep (j k:ℕ) (h:j≠k) :
    ∃ z:Circle, (z:ℂ)^j≠(z:ℂ)^k := by
  have hn:(j:ℝ)-(k:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast h)
  let t:=Real.pi/((j:ℝ)-(k:ℝ))
  refine ⟨Circle.exp t,?_⟩
  intro he
  have hh:Circle.exp t ^ j = Circle.exp t ^ k := Circle.coe_injective (by simpa using he)
  apply Circle.exp_pi_ne_one
  rw [show Real.pi=(j:ℝ)*t-(k:ℝ)*t by dsimp [t]; field_simp,
    Circle.exp_sub,Circle.exp_natCast_mul,Circle.exp_natCast_mul,hh,div_self']

lemma circle_pow_pair (j k:ℕ) :
    (∫ z:Circle, (z:ℂ)^j * conj ((z:ℂ)^k) ∂circleLaw) =
      if j=k then 1 else 0 := by
  by_cases he:j=k
  · subst k
    have hh (z:Circle) : (z:ℂ)^j*conj ((z:ℂ)^j)=1 := by
      rw [Complex.mul_conj,map_pow,Circle.normSq_coe,one_pow,Complex.ofReal_one]
    simp_rw [hh]
    simp
  · rw [if_neg he]
    apply FractalCollision.char_average circleLaw
    · intro u v
      simp only [Circle.coe_mul,mul_pow,map_mul]
      ring
    · obtain ⟨z,hz⟩:=circle_pow_sep j k he
      refine ⟨z,?_⟩
      intro h
      have hu : (z:ℂ)^k*conj ((z:ℂ)^k)=1 := by
        rw [Complex.mul_conj,map_pow,Circle.normSq_coe,one_pow,Complex.ofReal_one]
      apply hz
      calc
        _=((z:ℂ)^j)*(conj ((z:ℂ)^k)*(z:ℂ)^k):=by rw [mul_comm (conj ((z:ℂ)^k)),hu,mul_one]
        _=_:=by rw [←mul_assoc,h,one_mul]

lemma parseval (p:Polynomial ℝ) (n:ℕ) (hn:p.natDegree≤n) :
    (∫ z:Circle, Complex.normSq (p.eval₂ (algebraMap ℝ ℂ) (z:ℂ)) ∂circleLaw)=coeffMass p n := by
  have ht (i j:ℕ): Integrable (fun z:Circle=>
      ((p.coeff i:ℂ)*conj (p.coeff j:ℂ))*((z:ℂ)^i*conj ((z:ℂ)^j))) circleLaw := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul ((show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val).pow i |>.mul ((show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val).pow j).star)
    · exact HasCompactSupport.of_compactSpace _
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  have he (z:Circle): (Complex.normSq (p.eval₂ (algebraMap ℝ ℂ) (z:ℂ)):ℂ)=
      ∑ i∈range (n+1), ∑ j∈range (n+1),
        ((p.coeff i:ℂ)*conj (p.coeff j:ℂ))*((z:ℂ)^i*conj ((z:ℂ)^j)) := by
    rw [←Complex.mul_conj,eval₂_eq_sum_range' _ (by omega: p.natDegree<n+1),map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp [map_mul]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>ht i j))]
  simp_rw [integral_finsetSum _ (fun j _=>ht _ j),integral_const_mul,circle_pow_pair]
  unfold coeffMass
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · simp [Complex.conj_ofReal,Complex.ofReal_pow,pow_two]
  · intro j _ hji; simp [hji.symm]
  · intro hi'; exact (hi' hi).elim

def latent (d:Fin 4) (z:Circle) (y:Fin 4) : ℝ :=
  if y=d then (5+3*(z:ℂ).re)/8 else (1-(z:ℂ).re)/8

lemma realPart_bound (z:Circle) : -1≤(z:ℂ).re ∧ (z:ℂ).re≤1 := by
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  constructor <;> nlinarith [sq_nonneg (z:ℂ).im]

lemma latent_nonneg (d:Fin 4) (z:Circle) (y:Fin 4) : 0≤latent d z y := by
  unfold latent
  have h:=realPart_bound z
  split <;> linarith

lemma latent_sum (d:Fin 4) (z:Circle) : ∑ y,latent d z y=1 := by
  fin_cases d <;> simp [latent,Fin.sum_univ_succ] <;> ring

lemma latent_continuous (d y:Fin 4) : Continuous (fun z:Circle=>latent d z y) := by
  unfold latent
  split_ifs <;> exact (by fun_prop)

lemma row_r_exact (x y:Fin 4) :
    localAmp x y 1+localAmp x y 2+localAmp x y 3 =
      if y=x then 3/4 else -1/4 := by
  fin_cases x <;> fin_cases y <;> norm_num [localAmp,eigenBasis4,inverseBasis4]

lemma signed_r_exact (x y:Fin 4) :
    sgn 1*localAmp x y 1+sgn 2*localAmp x y 2+sgn 3*localAmp x y 3 =
      if y=move false x then -3/4 else 1/4 := by
  fin_cases x <;> fin_cases y <;> norm_num [sgn,localAmp,eigenBasis4,inverseBasis4,move]

lemma norm_phase (d y:Fin 4) (z:Circle) :
    Complex.normSq (((if y=d then (3/4:ℝ) else -1/4):ℂ)+((1/4:ℝ):ℂ)*(z:ℂ)) =
      latent d z y := by
  have hz:=Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  unfold latent
  split_ifs <;>
    norm_num [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im] <;> nlinarith

lemma norm_phase_signed (x y:Fin 4) (z:Circle) :
    Complex.normSq (((if y=move false x then (-3/4:ℝ) else 1/4):ℂ)+((1/4:ℝ):ℂ)*(z:ℂ)) =
      latent (move false x) (-z) y := by
  rw [←norm_phase]
  rw [←Complex.normSq_neg]
  congr 1
  simp only [Circle.coe_neg,neg_add_rev,neg_mul]
  split_ifs <;> push_cast <;> ring

section Rows
variable {K:Type*} [Fintype K]

lemma eval_row (x y:K→Fin 4) (z:Circle) :
    Complex.normSq ((polyOf (rowCoeff x y)).eval₂ (algebraMap ℝ ℂ) (z:ℂ)) =
      ∏ i,latent (x i) z (y i) := by
  rw [poly_linear]
  unfold linPoly
  change Complex.normSq (eval₂RingHom (algebraMap ℝ ℂ) (z:ℂ) _) = _
  rw [map_prod,map_prod]
  apply prod_congr rfl
  intro i _
  simp only [coe_eval₂RingHom,eval₂_add,eval₂_C,eval₂_mul,eval₂_X,rowCoeff]
  rw [row_r_exact,a_const]
  simp only [Complex.coe_algebraMap]
  simpa only [apply_ite,Complex.coe_algebraMap,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_one] using norm_phase (x i) (y i) z

lemma eval_signed_row (x y:K→Fin 4) (z:Circle) :
    Complex.normSq ((polyOf (signedRowCoeff x y)).eval₂ (algebraMap ℝ ℂ) (z:ℂ)) =
      ∏ i,latent (move false (x i)) (-z) (y i) := by
  rw [poly_linear]
  unfold linPoly
  change Complex.normSq (eval₂RingHom (algebraMap ℝ ℂ) (z:ℂ) _) = _
  rw [map_prod,map_prod]
  apply prod_congr rfl
  intro i _
  simp only [coe_eval₂RingHom,eval₂_add,eval₂_C,eval₂_mul,eval₂_X,signedRowCoeff,rowCoeff]
  have h0:sgn 0*localAmp (x i) (y i) 0=1/4:=by simp [sgn,a_const]
  rw [signed_r_exact,h0]
  simp only [Complex.coe_algebraMap]
  simpa only [apply_ite,Complex.coe_algebraMap,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_one] using norm_phase_signed (x i) (y i) z

theorem c4_mixture (x y:K→Fin 4) :
    P x y=((∫ z:Circle,∏ i,latent (x i) z (y i) ∂circleLaw)+
      ∫ z:Circle,∏ i,latent (move false (x i)) z (y i) ∂circleLaw)/2 := by
  rw [P_mass]
  have h₁: (polyOf (rowCoeff x y)).natDegree≤Fintype.card K := by
    rw [poly_linear]; exact linPoly_degree _ _
  have h₂: (polyOf (signedRowCoeff x y)).natDegree≤Fintype.card K := by
    rw [poly_linear]; exact linPoly_degree _ _
  rw [←parseval _ _ h₁,←parseval _ _ h₂]
  simp_rw [eval_row,eval_signed_row]
  congr 1
  have h:=integral_mul_left_eq_self (μ:=circleLaw)
    (fun z:Circle=>∏ i,latent (move false (x i)) z (y i)) (-1:Circle)
  rw [show (∫ z:Circle,∏ i,latent (move false (x i)) (-z) (y i) ∂circleLaw) = (∫ z:Circle,∏ i,latent (move false (x i)) z (y i) ∂circleLaw) by simpa only [neg_one_mul] using h]

end Rows

theorem latent_delta (d y:Fin 4) : latent d 1 y=if y=d then 1 else 0 := by
  simp [latent]
  split_ifs <;> norm_num

theorem latent_uniform (d y:Fin 4) : latent d (-1) y=1/4 := by
  unfold latent
  split_ifs <;> norm_num

#print axioms c4_mixture
#print axioms parseval
#print axioms latent_sum
#print axioms latent_delta
#print axioms latent_uniform
end FractalLatent
