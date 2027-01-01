import FractalFiniteInfoRenyiIIDExp
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset
open scoped BigOperators
namespace FractalFiniteInfoEntropy
open FractalEntropyFinite FractalPairEntropy FractalLatticeEntropy FractalInformationBounds
open FractalEmpirical FractalOverlap FractalIIDMoments FractalDensitySpectrum
variable {V K W A:Type*} [Fintype V] [DecidableEq V] [Fintype K]
  [Fintype W] [DecidableEq W] [Nonempty W] [Fintype A] [Nonempty A] {r:ℕ}

/-- The actual grouped word probability law has bounded exponential
moment at the square-root scale. The bound uses finitely many scalar
MGFs and is independent of the exponentially growing word space. -/
theorem iid_grouped_exp_cost (b:V→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (E:(K→V)→W) (z:W→Fin r→ℤ) (a:V→Fin r→ℤ)
    (ha:∀ w k,z (E w) k=intLabelSum (fun i=>a i k) w)
    (B:ℝ) (hB:0≤B)
    (hbound:∀ i k,|(a i k:ℝ)-mean (fun v=>Complex.normSq (b v)) (fun v=>(a v k:ℝ))|≤B)
    (ht:(r:ℝ)*B≤Real.sqrt ((Fintype.card K:ℝ)+1)):
    ∑ i,groupMass E (wordAmp b) i*Real.exp
        (latticeCost z (fun k=>roundCenter (fun v=>Complex.normSq (b v)) (fun v=>a v k) (Fintype.card K))
          (Real.sqrt ((Fintype.card K:ℝ)+1)) i)
      ≤2*((r:ℝ)+1)*Real.exp ((r:ℝ)+(r:ℝ)^2*B^2/2+(r:ℝ)^3*B^3) := by
  let p:=fun v=>Complex.normSq (b v)
  let L:=Real.sqrt ((Fintype.card K:ℝ)+1)
  let c:=fun k=>roundCenter p (fun v=>a v k) (Fintype.card K)
  have hL:0<L:=by dsimp [L]; positivity
  rw [grouped_moment]
  change expect p (fun w:K→V=>Real.exp (latticeCost z c L (E w)))≤_
  by_cases hr:r=0
  · subst r
    simp [latticeCost,expect_const p hb]
  haveI : NeZero r:=⟨hr⟩
  let C:=2*Real.exp ((r:ℝ)+(r:ℝ)^2*B^2/2+(r:ℝ)^3*B^3)
  have hC:0≤C:=by dsimp [C]; positivity
  let D:=fun (w:K→V) (k:Fin r)=>|((z (E w) k-c k:ℤ):ℝ)|
  have hpoint (w:K→V):Real.exp (latticeCost z c L (E w))≤∑ k:Fin r,Real.exp ((r:ℝ)*D w k/L):=by
    obtain ⟨k,hk,hmax⟩:=exists_max_image univ (D w) (by simp: (univ:Finset (Fin r)).Nonempty)
    apply (Real.exp_le_exp.2 _).trans (single_le_sum (fun j _=>Real.exp_nonneg _) hk)
    unfold latticeCost
    change (∑ j,D w j/L)≤(r:ℝ)*D w k/L
    calc
      _≤∑ j:Fin r,D w k/L:=sum_le_sum fun j hj=>div_le_div_of_nonneg_right (hmax j hj) hL.le
      _=_:=by simp [mul_div_assoc]
  have hk (k:Fin r):expect p (fun w:K→V=>Real.exp ((r:ℝ)*D w k/L))≤C:=by
    unfold D c L C
    simp_rw [ha]
    exact iid_exp_rounded_coordinate p (fun v=>a v k) (fun _=>Complex.normSq_nonneg _) hb B r hB (Nat.cast_nonneg _) (fun i=>hbound i k) ht
  calc
    _≤expect p (fun w:K→V=>∑ k:Fin r,Real.exp ((r:ℝ)*D w k/L)):=expect_mono p (fun _=>Complex.normSq_nonneg _) _ _ hpoint
    _=∑ k:Fin r,expect p (fun w:K→V=>Real.exp ((r:ℝ)*D w k/L)):=expect_sum _ _
    _≤∑ _k:Fin r,C:=sum_le_sum fun k _=>hk k
    _≤_:=by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold C
      nlinarith [Real.exp_nonneg ((r:ℝ)+(r:ℝ)^2*B^2/2+(r:ℝ)^3*B^3)]

/-- The required rank-r logarithmic Rényi bound for the actual grouped
pure strong-power spectral law, not merely arbitrary low-dimensional
probability labels. -/
theorem iid_grouped_renyi_log (b:V→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (E:(K→V)→W) (z:W→Fin r→ℤ) (s:W→A)
    (hlabel:Function.Injective (fun i=>(s i,z i)))
    (a:V→Fin r→ℤ) (ha:∀ w k,z (E w) k=intLabelSum (fun i=>a i k) w)
    (B α:ℝ) (hB:0≤B) (hα:0<α) (hα1:α<1)
    (hbound:∀ i k,|(a i k:ℝ)-mean (fun v=>Complex.normSq (b v)) (fun v=>(a v k:ℝ))|≤B)
    (ht:(r:ℝ)*B≤Real.sqrt ((Fintype.card K:ℝ)+1)):
    renyi (groupMass E (wordAmp b)) α≤
      (r:ℝ)/2*Real.log ((Fintype.card K:ℝ)+1)+Real.log (Fintype.card A:ℝ)+
      r*Real.log (1+2*(1-α)/α)+α/(1-α)*Real.log
        (2*((r:ℝ)+1)*Real.exp ((r:ℝ)+(r:ℝ)^2*B^2/2+(r:ℝ)^3*B^3)) := by
  apply grouped_renyi_log_scale _ (groupMass_nonneg _ _) ((groupMass_sum _ _).trans (wordAmp_normalized b hb))
    z s hlabel (fun k=>roundCenter (fun v=>Complex.normSq (b v)) (fun v=>a v k) (Fintype.card K))
    (Fintype.card K) α _ hα hα1 (by positivity)
  exact iid_grouped_exp_cost b hb E z a ha B hB hbound ht
#print axioms iid_grouped_exp_cost
#print axioms iid_grouped_renyi_log
end FractalFiniteInfoEntropy
