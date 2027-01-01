import FractalTimeActualSpatialTV
noncomputable section
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments
variable {V:Type*} [Fintype V] [DecidableEq V]

def criticalCut (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ) (w:Fin n→V):Prop :=
  criticalClock p E c s n*c n*|(∏ i,E (w i))|≤Real.exp (-(Real.sqrt (Real.sqrt n)))

def criticalAddCut (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ):ℝ :=
  -(logThreshold p E (criticalClock p E c s (n+1)) (c (n+1)) (Real.exp (-(Real.sqrt (Real.sqrt (n+1))))) (n+1))*
    (Real.sqrt ((n:ℝ)+1)/Real.sqrt n)

theorem sqrt_succ_ratio : Tendsto (fun n:ℕ=>Real.sqrt ((n:ℝ)+1)/Real.sqrt n) atTop (𝓝 1) := by
  have hinv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h:=hinv.const_add 1
  rw [add_zero] at h
  have h':=h.sqrt
  rw [Real.sqrt_one] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [←Real.sqrt_div (by positivity : 0≤(n:ℝ)+1)]
  congr 1
  field_simp

theorem criticalAddCut_limit (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hv:0<variance p (fun j=>Real.log |E j|)):
    Tendsto (criticalAddCut p E c s) atTop (𝓝 s) := by
  have ht:=critical_threshold_limit p E c (fun n=>Real.exp (-(Real.sqrt (Real.sqrt n)))) s hv
    (by simp_rw [Real.log_exp,neg_div]; simpa using quarter_width_ratio.neg)
  have ht':=ht.comp (tendsto_add_atTop_nat 1)
  have h:=ht'.neg.mul sqrt_succ_ratio
  unfold criticalAddCut
  simpa [Function.comp_def] using h

theorem criticalCut_add_iff (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hv:0<variance p (fun j=>Real.log |E j|)) (hc:∀ n,0<c n)
    (n:ℕ) (hn:0<n) (w:Fin (n+1)→V) (he:∀ i,E (w i)≠0):
    criticalCut p E c s (n+1) w ↔ criticalAddCut p E c s n≤
      (Real.sqrt n)⁻¹*(∑ i,-logStandard p E (w i)) := by
  unfold criticalCut
  rw [product_threshold_iff p E hv (criticalClock p E c s (n+1)) (c (n+1)) (Real.exp (-(Real.sqrt (Real.sqrt ((n+1:ℕ):ℝ))))) (Real.exp_pos _) (hc _) (Real.exp_pos _) _ (Nat.succ_pos _) w he]
  unfold criticalAddCut standardizedSum
  have hN:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hN':0<Real.sqrt ((n:ℝ)+1):=Real.sqrt_pos.2 (by positivity)
  rw [Finset.sum_neg_distrib]
  push_cast
  rw [show (Real.sqrt (n:ℝ))⁻¹ * -(∑ i,logStandard p E (w i)) =
    -(∑ i,logStandard p E (w i))/Real.sqrt n by ring]
  rw [show -(logThreshold p E (criticalClock p E c s (n+1)) (c (n+1))
    (Real.exp (-(Real.sqrt (Real.sqrt ((n:ℝ)+1))))) (n+1))*
    (Real.sqrt ((n:ℝ)+1)/Real.sqrt n)=
    (-(logThreshold p E (criticalClock p E c s (n+1)) (c (n+1))
    (Real.exp (-(Real.sqrt (Real.sqrt ((n:ℝ)+1))))) (n+1))*Real.sqrt ((n:ℝ)+1))/Real.sqrt n by ring,
    div_le_div_iff_of_pos_right hN]
  rw [show (Real.sqrt ((n:ℝ)+1))⁻¹*(∑ i,logStandard p E (w i))=
       (∑ i,logStandard p E (w i))/Real.sqrt ((n:ℝ)+1) by ring,
    div_le_iff₀ hN']
  constructor <;> intro h <;> linarith

#print axioms sqrt_succ_ratio
#print axioms criticalAddCut_limit
#print axioms criticalCut_add_iff

theorem coherentWord_congr_visible {K:Type*} [Fintype K] (U:Matrix V V ℂ) (x:V)
    (P Q:(K→V)→Prop)
    (h:∀ w,(∀ i,U x (w i)≠0)→(P w↔Q w)) (y:K→V):
    coherentWord U x P y=coherentWord U x Q y := by
  unfold coherentWord
  apply sum_congr rfl
  intro w hw
  by_cases hw':∀ i,U x (w i)≠0
  · simp [h w hw']
  · push_neg at hw'
    obtain ⟨i,hi⟩:=hw'
    have hz:(∏ i,U (y i) (w i)*conj (U x (w i)))=0:=
      prod_eq_zero (mem_univ i) (by simp [hi])
    simp [hz]

theorem criticalCut_coherent (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|)) (hc:∀ n,0<c n)
    (he:∀ i,U x i≠0→E i≠0)
    (n:ℕ) (hn:0<n) (y:Fin (n+1)→V):
    coherentWord U x (criticalCut (fun i=>Complex.normSq (U x i)) E c s (n+1)) y=
      coherentWord U x (fun w=>criticalAddCut (fun i=>Complex.normSq (U x i)) E c s n≤
        (Real.sqrt n)⁻¹*(∑ i,-logStandard (fun j=>Complex.normSq (U x j)) E (w i))) y := by
  apply coherentWord_congr_visible
  intro w hw
  exact criticalCut_add_iff _ E c s hv hc n hn w (fun i=>he _ (hw i))

def criticalRadius (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ):ℝ:=
  radiusFrac U x (fun i=>-logStandard (fun j=>Complex.normSq (U x j)) E i)
    (criticalAddCut (fun i=>Complex.normSq (U x i)) E c s) (n-1)

theorem critical_hamming (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (hc:∀ n,0<c n) (he:∀ i,U x i≠0→E i≠0):
    Tendsto (criticalRadius U x E c s) atTop (𝓝 0) ∧
    Tendsto (fun n=>eventMass (fun y:Fin n→V=>Complex.normSq
      (coherentWord U x (criticalCut (fun i=>Complex.normSq (U x i)) E c s n) y))
      (fun y=>¬mismatch (fun _=>x) y≤(n:ℝ)*criticalRadius U x E c s n)) atTop (𝓝 0) := by
  let p:V→ℝ:=fun i=>Complex.normSq (U x i)
  let f:V→ℝ:=fun i=>-logStandard p E i
  let a:=criticalAddCut p E c s
  have h0:∑ i,p i*f i=0:=by
    unfold f
    simp_rw [mul_neg]
    rw [sum_neg_distrib,logStandard_mean p E hu,neg_zero]
  have h1:∑ i,p i*(f i)^2=1:=by unfold f; simp_rw [neg_sq,logStandard_second p E hv]
  obtain ⟨imin,_,hmin⟩:=Finset.exists_min_image (univ:Finset V) f (by exact ⟨x,mem_univ _⟩)
  obtain ⟨imax,_,hmax⟩:=Finset.exists_max_image (univ:Finset V) f (by exact ⟨x,mem_univ _⟩)
  have h:=coherent_hamming_tail_zero U hU x f a s hu h0 h1 (f imin) (f imax)
      (fun i=>⟨hmin i (mem_univ _),hmax i (mem_univ _)⟩) (criticalAddCut_limit p E c s hv)
  have hsub:Tendsto (fun n:ℕ=>n-1) atTop atTop:=by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    omega
  constructor
  · exact h.1.comp hsub
  · have ht:=h.2.comp hsub
    apply squeeze_zero' _ _ ht
    · exact Eventually.of_forall fun n=>sum_nonneg fun y _=>by
        split_ifs <;> simp [Complex.normSq_nonneg]
    · filter_upwards [eventually_ge_atTop 2] with n hn
      obtain ⟨k,rfl⟩:∃ k,n=k+1:=⟨n-1,by omega⟩
      have hk:0<k:=by omega
      simp only [Function.comp_apply,Nat.add_sub_cancel]
      unfold eventMass criticalRadius
      simp only [Nat.add_sub_cancel,p,f,a]
      apply sum_le_sum
      intro y hy
      rw [criticalCut_coherent U x E c s hv hc he k hk y]
      push_cast
      by_cases hh:mismatch (fun _=>x) y≤((k:ℝ)+1)*
        radiusFrac U x (fun i=>-logStandard (fun j=>Complex.normSq (U x j)) E i)
          (criticalAddCut (fun i=>Complex.normSq (U x i)) E c s) k
      · rw [if_neg (not_not.mpr hh)]
        split_ifs <;> simp [Complex.normSq_nonneg]
      · have hh':((k:ℝ)+1)*radiusFrac U x (fun i=>-logStandard (fun j=>Complex.normSq (U x j)) E i)
          (criticalAddCut (fun i=>Complex.normSq (U x i)) E c s) k≤mismatch (fun _=>x) y:=le_of_lt (lt_of_not_ge hh)
        simp [hh,hh']

#print axioms coherentWord_congr_visible
#print axioms criticalCut_coherent
#print axioms critical_hamming

def energyLabels (E:V→ℝ) (n:ℕ):Finset ℝ:= univ.image (fun w:Fin n→V=>∏ i,E (w i))

def criticalSector (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ)
    (w:Fin n→V) (l:↥(energyLabels E n)):Prop:=
  criticalCut p E c s n w ∧ (∏ i,E (w i))=l.val

theorem critical_spatial_hybrid_tv (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (hc:∀ n,0<c n) (he:∀ i,U x i≠0→E i≠0)
    (fast:(n:ℕ)→(Fin n→V)→ℝ):
    Tendsto (fun n => (∑ y:Fin n→V,|(Complex.normSq (coherentWord U x
      (criticalCut (fun i=>Complex.normSq (U x i)) E c s n) y)+fast n y)-
      (dephasedWord U x (criticalSector (fun i=>Complex.normSq (U x i)) E c s n) y+fast n y)|)/2)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
  let p:V→ℝ:=fun i=>Complex.normSq (U x i)
  have h:=critical_hamming U hU x E c s hu hv hc he
  apply actual_word_spatial_tv U hU x hu E he hv (criticalCut p E c s) (criticalSector p E c s)
    (fun n w l h=>h.1) _ _ _ fast (criticalRadius U x E c s) h.1 _ _ h.2
  · intro n w hw
    refine ⟨⟨∏ i,E (w i),?_⟩,hw,rfl⟩
    unfold energyLabels
    exact Finset.mem_image.mpr ⟨w,mem_univ _,rfl⟩
  · intro n w l l' h h'
    exact Subtype.ext (h.2.symm.trans h'.2)
  · intro n w v l hw hv
    exact hw.2.trans hv.2.symm
  · exact critical_slow_mass p E (fun _=>Complex.normSq_nonneg _) hu hv
      (fun i hi=>he i (fun h=>hi (by simp [p,h]))) c hc s

#print axioms critical_spatial_hybrid_tv
end FractalTimeGrouping
