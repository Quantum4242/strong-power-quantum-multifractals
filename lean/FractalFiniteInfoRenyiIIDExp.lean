import FractalFiniteInfoRenyiSpectral
import FractalOverlapChernoff
import FractalIIDMoments
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset
open scoped BigOperators
namespace FractalFiniteInfoEntropy
open FractalEntropyFinite FractalPairEntropy FractalLatticeEntropy FractalInformationBounds
open FractalEmpirical FractalOverlap FractalIIDMoments FractalDensitySpectrum
variable {V K:Type*} [Fintype V] [DecidableEq V] [Fintype K]

lemma iid_exp_signed_bound (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hm:∑ i,p i*f i=0) (B t:ℝ) (hB:0≤B) (hbound:∀ i,|f i|≤B)
    (ht:|t| *B≤1) :
    expect (K:=K) p (fun w=>Real.exp (t*sampleSum f w))≤
      Real.exp ((Fintype.card K:ℝ)*(t^2*B^2/2+ |t|^3*B^3)):=by
  have hv:∑ i,p i*(f i)^2≤B^2:=by
    calc
      _≤∑ i,p i*B^2:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
        (by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound i) _) (hp i)
      _=_:=by rw [←sum_mul,hs,one_mul]
  rw [mgf_product]
  have h:=mgf_taylor p f hp hs hm hv B hB hbound t ht
  exact (pow_le_pow_left₀ (mgf_nonneg p f hp t) h _).trans_eq (by rw [Real.exp_nat_mul])

/-- Uniform exponential moment of a rounded centered iid integer sum
on the square-root scale. The finite early-depth condition becomes
automatic as the number of factors grows. -/
theorem iid_exp_rounded_coordinate (p:V→ℝ) (a:V→ℤ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (B C:ℝ) (hB:0≤B) (hC:0≤C)
    (hbound:∀ i,|(a i:ℝ)-mean p (fun v=>(a v:ℝ))|≤B)
    (ht:C*B≤Real.sqrt ((Fintype.card K:ℝ)+1)):
    expect (K:=K) p (fun w=>Real.exp (C* |((intLabelSum a w-roundCenter p a (Fintype.card K):ℤ):ℝ)|/
      Real.sqrt ((Fintype.card K:ℝ)+1))) ≤ 2*Real.exp (C+C^2*B^2/2+C^3*B^3):=by
  let N:ℝ:=Fintype.card K
  let L:=Real.sqrt (N+1)
  let t:=C/L
  let f:=fun i=>(a i:ℝ)-mean p (fun v=>(a v:ℝ))
  have hN:0≤N:=Nat.cast_nonneg _
  have hL:0<L:=Real.sqrt_pos.2 (by linarith)
  have hLsq:L^2=N+1:=Real.sq_sqrt (by linarith)
  have hL1:1≤L:=by nlinarith [sq_nonneg L]
  have htp:0≤t:=div_nonneg hC hL.le
  have ht':t*B≤1:=by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    exact (div_le_one hL).2 ht
  have hm:∑ i,p i*f i=0:=centered_mean_zero p (fun v=>(a v:ℝ)) hs
  have hpos:=iid_exp_signed_bound (K:=K) p f hp hs hm B t hB hbound (by simpa [abs_of_nonneg htp] using ht')
  have hneg:=iid_exp_signed_bound (K:=K) p f hp hs hm B (-t) hB hbound (by simpa [abs_of_nonneg htp] using ht')
  have he:N*(t^2*B^2/2+ |t|^3*B^3)≤C^2*B^2/2+C^3*B^3:=by
    have h1:N*t^2≤C^2:=by
      dsimp [t]
      rw [div_pow]
      have hL2:0<L^2:=by positivity
      rw [←mul_div_assoc,div_le_iff₀ hL2,hLsq]
      nlinarith [sq_nonneg C]
    have htC:t≤C:=by
      dsimp [t]
      exact (div_le_iff₀ hL).2 (by nlinarith)
    have h2:N*t^3≤C^3:=by
      rw [pow_succ,←mul_assoc]
      exact (mul_le_mul_of_nonneg_right h1 htp).trans (by simpa [pow_succ] using mul_le_mul_of_nonneg_left htC (sq_nonneg C))
    rw [abs_of_nonneg htp]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg B),mul_le_mul_of_nonneg_right h2 (pow_nonneg hB 3)]
  have hneg' : expect (K:=K) p (fun w=>Real.exp ((-t)*sampleSum f w))≤Real.exp (C^2*B^2/2+C^3*B^3):=by
    apply hneg.trans
    rw [neg_sq,abs_neg]
    exact Real.exp_le_exp.2 he
  have hpos':expect (K:=K) p (fun w=>Real.exp (t*sampleSum f w))≤Real.exp (C^2*B^2/2+C^3*B^3):=
    hpos.trans (Real.exp_le_exp.2 he)
  have hpoint (w:K→V):Real.exp (C* |((intLabelSum a w-roundCenter p a (Fintype.card K):ℤ):ℝ)|/L)≤
      Real.exp C*(Real.exp (t*sampleSum f w)+Real.exp (-t*sampleSum f w)):=by
    let d:=N*mean p (fun v=>(a v:ℝ))
    have hround:0≤d-(roundCenter p a (Fintype.card K):ℝ) ∧ d-(roundCenter p a (Fintype.card K):ℝ)≤1:=by
      change 0≤d-(⌊d⌋:ℝ) ∧ d-(⌊d⌋:ℝ)≤1
      exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one d]⟩
    have hd:((intLabelSum a w-roundCenter p a (Fintype.card K):ℤ):ℝ)=
      sampleSum f w+(d-(roundCenter p a (Fintype.card K):ℝ)):=by
      unfold intLabelSum sampleSum f d
      simp [sum_sub_distrib,N]
    have hh:|((intLabelSum a w-roundCenter p a (Fintype.card K):ℤ):ℝ)|≤ |sampleSum f w|+1:=by
      rw [hd]
      exact (abs_add_le _ _).trans (add_le_add_right (show |d-(roundCenter p a (Fintype.card K):ℝ)|≤1 by rw [abs_of_nonneg hround.1]; exact hround.2) _)
    have htC:t≤C:=by dsimp [t]; exact (div_le_iff₀ hL).2 (by nlinarith)
    have hc:C* |((intLabelSum a w-roundCenter p a (Fintype.card K):ℤ):ℝ)|/L≤C+t* |sampleSum f w|:=by
      have h:=mul_le_mul_of_nonneg_left hh htp
      rw [show C*|((intLabelSum a w-roundCenter p a (Fintype.card K):ℤ):ℝ)|/L=t*|((intLabelSum a w-roundCenter p a (Fintype.card K):ℤ):ℝ)| by dsimp [t]; ring]
      linarith
    refine (Real.exp_le_exp.2 hc).trans ?_
    rw [Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases le_total 0 (sampleSum f w) with hh|hh
    · rw [abs_of_nonneg hh]; linarith [Real.exp_nonneg (-t*sampleSum f w)]
    · rw [abs_of_nonpos hh, mul_neg,←neg_mul]; linarith [Real.exp_nonneg (t*sampleSum f w)]
  calc
    _≤expect p (fun w:K→V=>Real.exp C*(Real.exp (t*sampleSum f w)+Real.exp (-t*sampleSum f w))):=
      expect_mono p hp _ _ hpoint
    _=Real.exp C*(expect p (fun w:K→V=>Real.exp (t*sampleSum f w))+
      expect p (fun w:K→V=>Real.exp (-t*sampleSum f w))):=by
      rw [expect_const_mul,FractalIIDMoments.expect_add]
    _≤Real.exp C*(Real.exp (C^2*B^2/2+C^3*B^3)+Real.exp (C^2*B^2/2+C^3*B^3)):=
      mul_le_mul_of_nonneg_left (add_le_add hpos' hneg') (Real.exp_nonneg _)
    _=2*(Real.exp C*Real.exp (C^2*B^2/2+C^3*B^3)):=by ring
    _=_:=by rw [←Real.exp_add]; congr 2; ring
#print axioms iid_exp_signed_bound
#print axioms iid_exp_rounded_coordinate
end FractalFiniteInfoEntropy
