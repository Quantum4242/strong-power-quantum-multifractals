import FractalFisherC5Prior
import FractalFisherC5Physical

/-! The two-circle latent prior represents every actual strong-power
Cesàro position marginal of the ordinary five-cycle, at the all-zero start. -/
noncomputable section
open Real Finset Classical MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate
namespace FractalFisher
open FractalPhysical FractalCollision

def c5Label (i:Fin 5) : Fin 3 := (![0,1,2,1,2]:Fin 5→Fin 3) i
def c5Value (i:Fin 3) : ℝ := (![3,c5Phi,c5Psi]:Fin 3→ℝ) i
def c5Phase (z:Circle×Circle) (i:Fin 3) : ℂ :=
  (![1,(z.1:ℂ),(z.2:ℂ)]:Fin 3→ℂ) i
variable {K:Type*} [Fintype K]

def c5Count (w:K→Fin 5) (i:Fin 3) : ℕ :=
  (univ.filter (fun k => c5Label (w k)=i)).card

lemma c5Count_total (w:K→Fin 5) : c5Count w 0+c5Count w 1+c5Count w 2=Fintype.card K := by
  have h : ∑ j:Fin 3,c5Count w j=Fintype.card K := by
    exact (card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=fun k=>c5Label (w k))
       (fun _ _=>mem_univ _)).symm
  simpa [Fin.sum_univ_succ,add_assoc] using h

lemma c5Energy_eq (w:K→Fin 5) : energy c5Eigen w=
    (3:ℝ)^c5Count w 0*c5Phi^c5Count w 1*c5Psi^c5Count w 2 := by
  have he (i:Fin 5):c5Eigen i=c5Value (c5Label i) := by fin_cases i <;> rfl
  unfold energy
  simp_rw [he]
  have h := prod_fiberwise_eq_prod_filter' (univ:Finset K) (univ:Finset (Fin 3))
    (fun k=>c5Label (w k)) c5Value
  simp only [mem_univ,filter_true_of_mem (fun _ _=>trivial),prod_const] at h
  simpa [c5Count,c5Value,Fin.prod_univ_succ,mul_assoc] using h.symm

lemma c5Energy_ne (w:K→Fin 5) : energy c5Eigen w≠0 := by
  rw [c5Energy_eq]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (lt_trans zero_lt_one phi_gt).ne'))
    (pow_ne_zero _ psi_neg.ne)

lemma c5Energy_count (a b:K→Fin 5) :
    energy c5Eigen a=energy c5Eigen b ↔ c5Count a 1=c5Count b 1 ∧ c5Count a 2=c5Count b 2 := by
  have ht := (c5Count_total a).trans (c5Count_total b).symm
  rw [c5Energy_eq,c5Energy_eq]
  constructor
  · intro h
    exact (c5_product_rigidity _ _ _ _ _ _ ht h).2
  · rintro ⟨h1,h2⟩
    have h0:c5Count a 0=c5Count b 0:=by omega
    rw [h0,h1,h2]

def c5Char (z:Circle×Circle) (w:K→Fin 5) : ℂ :=
  (z.1:ℂ)^c5Count w 1 * (z.2:ℂ)^c5Count w 2

lemma c5Char_prod (z:Circle×Circle) (w:K→Fin 5) :
    c5Char z w=∏ i,c5Phase z (c5Label (w i)) := by
  have h := prod_fiberwise_eq_prod_filter' (univ:Finset K) (univ:Finset (Fin 3))
    (fun k=>c5Label (w k)) (c5Phase z)
  simp only [mem_univ,filter_true_of_mem (fun _ _=>trivial),prod_const] at h
  simpa [c5Count,c5Phase,c5Char,Fin.prod_univ_succ,mul_assoc] using h

lemma c5Char_mul (u v:Circle×Circle) (w:K→Fin 5):
    c5Char (u*v) w=c5Char u w*c5Char v w := by
  unfold c5Char
  simp only [Prod.fst_mul,Prod.snd_mul,Circle.coe_mul,mul_pow]
  ring

lemma c5Char_norm (z:Circle×Circle) (w:K→Fin 5) : ‖c5Char z w‖=1 := by
  simp [c5Char,norm_mul,norm_pow,Circle.norm_coe]

lemma c5Char_same (a b:K→Fin 5) (h:energy c5Eigen a=energy c5Eigen b) (z:Circle×Circle):
    c5Char z a=c5Char z b := by
  obtain ⟨h1,h2⟩ := (c5Energy_count a b).mp h
  simp [c5Char,h1,h2]

lemma c5Char_sep (a b:K→Fin 5) (h:energy c5Eigen a≠energy c5Eigen b) :
    ∃ z:Circle×Circle,c5Char z a≠c5Char z b := by
  by_cases h1:c5Count a 1=c5Count b 1
  · have h2:c5Count a 2≠c5Count b 2 := fun hh=>h ((c5Energy_count a b).2 ⟨h1,hh⟩)
    obtain ⟨z,hz⟩ := FractalLatent.circle_pow_sep _ _ h2
    exact ⟨(1,z),by simpa [c5Char] using hz⟩
  · obtain ⟨z,hz⟩ := FractalLatent.circle_pow_sep _ _ h1
    exact ⟨(z,1),by simpa [c5Char] using hz⟩

lemma c5Char_cont (w:K→Fin 5) : Continuous (fun z:Circle×Circle=>c5Char z w) := by
  unfold c5Char
  fun_prop

lemma c5Char_integrable (a b:K→Fin 5) :
    Integrable (fun z:Circle×Circle=>c5Char z a * conj (c5Char z b)) c5Haar := by
  letI := c5Haar_prob
  exact ((c5Char_cont a).mul ((c5Char_cont b).star)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma c5LocalReadout (z:Circle×Circle) (j:Fin 5) :
    (∑ i:Fin 5,(c5Basis:Matrix (Fin 5) (Fin 5) ℂ) 0 i*
      (↑c5Basis⁻¹:Matrix (Fin 5) (Fin 5) ℂ) i j*c5Phase z (c5Label i)) =
      (1+2*(c5A j:ℂ)*(z.1:ℂ)+2*(c5B j:ℂ)*(z.2:ℂ))/5 := by
  change (∑ i:Fin 5,c5BasisRaw 0 i*c5InvRaw i j*c5Phase z (c5Label i))=_
  simp [Fin.sum_univ_succ,c5BasisRaw,c5InvRaw,c5Phase,c5Label,c5A,c5B,c5S,c5T]
  fin_cases j <;> simp [c5A,c5B,c5S,c5T] <;> ring

lemma c5Amp_eq (z:Circle×Circle) (y:K→Fin 5) :
    charAmp (energy c5Eigen) (ampCoeff c5Basis (fun _=>0) y) c5Char z =
      ∏ k,(1+2*(c5A (y k):ℂ)*(z.1:ℂ)+2*(c5B (y k):ℂ)*(z.2:ℂ))/5 := by
  unfold charAmp
  simp only [if_pos (c5Energy_ne _), c5Char_prod]
  simp_rw [←c5LocalReadout]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  unfold ampCoeff
  rw [←prod_mul_distrib]

def c5Word (y:K→Fin 5) (p:Fin 5→ℝ) : ℝ := ∏ k,p (y k)

theorem c5_prior_formula (y:K→Fin 5) :
    (dephased c5Eigen c5Basis (fun _=>0) y) =
    (∫ p, c5Word y p ∂c5Prior : ℝ) := by
  letI := c5Haar_prob
  letI : c5Haar.IsMulLeftInvariant := by unfold c5Haar; infer_instance
  have h := collision_character_formula c5Haar (energy c5Eigen)
    (ampCoeff c5Basis (fun _=>0) y) c5Char c5Char_mul c5Char_norm
    c5Char_same c5Char_sep c5Char_integrable
  change dephased c5Eigen c5Basis (fun _=>0) y = _ at h
  have hn : zeroAmp (energy c5Eigen) (ampCoeff c5Basis (fun _=>0) y)=0 := by
    simp only [zeroAmp,if_neg (c5Energy_ne _),sum_const_zero]
  rw [hn,Complex.normSq_zero,Complex.ofReal_zero,zero_add] at h
  simp_rw [c5Amp_eq,map_prod Complex.normSq] at h
  unfold c5Prior
  have hm : Measurable (c5Word y) := by unfold c5Word; fun_prop
  rw [integral_map c5Latent_cont.measurable.aemeasurable hm.aestronglyMeasurable,
    ←integral_complex_ofReal]
  simpa [c5Word,c5Latent] using h

theorem c5_actual_prior (y:K→Fin 5) :
    Tendsto (fun T:ℝ => FractalCesaro.avg (fun t =>
      (Complex.normSq (CyclePilotMatrix.evolution (FractalProduct.strongAdj c5Shift) t
        (fun _=>0) y):ℂ)) T) atTop
      (𝓝 ((∫ p,c5Word y p ∂c5Prior:ℝ):ℂ)) := by
  rw [←c5_prior_formula]
  exact actual_strong_cesaro c5Shift c5Basis c5Eigen c5_spectral (fun _=>0) y

#print axioms c5_prior_formula
#print axioms c5_actual_prior
end FractalFisher
