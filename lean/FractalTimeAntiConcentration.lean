import FractalTimeLogProfile
noncomputable section
open Finset Classical MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace FractalTimeCLT
open FractalEmpirical FractalIIDMoments
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem equal_log_word_pair_bound (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (h0:∑ i,p i*f i=0) (h1:∑ i,p i*(f i)^2=1):
    Tendsto (fun n=>∑ w:Fin n→V,∑ v:Fin n→V,
      if (∑ i,f (w i))=∑ i,f (v i) then prob p w*prob p v else 0)
      atTop (𝓝 0) := by
  let q:V×V→ℝ:=fun i=>p i.1*p i.2
  let g:V×V→ℝ:=fun i=>(f i.1-f i.2)/Real.sqrt 2
  have hq:∀ i,0≤q i:=fun i=>mul_nonneg (hp _) (hp _)
  have hqs:∑ i,q i=1:=by simp [Fintype.sum_prod_type,q,←mul_sum,hs]
  have hg0:∑ i,q i*g i=0:=by
    unfold q g
    simp only [Fintype.sum_prod_type,←mul_div_assoc,←sum_div]
    have he (i:V): (∑ j,p i*p j*(f i-f j))=p i*f i:=by
      have hh (j:V):p i*p j*(f i-f j)=(p i*f i)*p j-p i*(p j*f j):=by ring
      simp_rw [hh,sum_sub_distrib,←mul_sum,hs,h0]
      ring
    simp_rw [he,h0,zero_div]
  have hg1:∑ i,q i*(g i)^2=1:=by
    unfold q g
    simp only [Fintype.sum_prod_type,div_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ)),←mul_div_assoc,←sum_div]
    have he (i:V):(∑ j,p i*p j*(f i-f j)^2)=p i*(f i)^2+p i:=by
      have hh (j:V):p i*p j*(f i-f j)^2=
        p i*(f i)^2*p j+p i*(p j*(f j)^2)-2*(p i*f i)*(p j*f j):=by ring
      simp_rw [hh,sum_sub_distrib,sum_add_distrib,←mul_sum,hs,h0,h1]
      ring
    simp_rw [he,sum_add_distrib,h1,hs]
    norm_num
  have h2:=wordProb_CDF q g hq hqs hg0 hg1 0
  have h3:=wordProb_CDF_moving q g hq hqs hg0 hg1 (fun n=>-(Real.sqrt n)⁻¹) 0
      (by simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).neg)
  have hdiff:=h2.sub h3
  rw [sub_self] at hdiff
  apply squeeze_zero' (f:=fun n=>∑ w:Fin n→V,∑ v:Fin n→V,
     if (∑ i,f (w i))=∑ i,f (v i) then prob p w*prob p v else 0) _ _ hdiff
  · exact Filter.Eventually.of_forall fun n=>sum_nonneg fun w _=>sum_nonneg fun v _=>by
      split_ifs <;> simp [prob_nonneg p hp,mul_nonneg]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [←sum_sub_distrib]
    let e : (Fin n→V×V) ≃ (Fin n→V) × (Fin n→V) :=
      ⟨fun w=>(fun i=>(w i).1,fun i=>(w i).2),fun z i=>(z.1 i,z.2 i),fun _=>rfl,fun _=>rfl⟩
    have hsum : (∑ w:Fin n→V,∑ v:Fin n→V,
       if (∑ i,f (w i))=(∑ i,f (v i)) then prob p w*prob p v else 0) =
       ∑ z:Fin n→V×V,if (∑ i,f (z i).1)=(∑ i,f (z i).2) then prob q z else 0 := by
      rw [←Fintype.sum_prod_type (fun z:(Fin n→V)×(Fin n→V)=>if (∑ i,f (z.1 i))=(∑ i,f (z.2 i)) then prob p z.1*prob p z.2 else 0)]
      apply (Fintype.sum_equiv e _ _ ?_).symm
      intro z
      simp [e,prob,q,Finset.prod_mul_distrib]
    rw [hsum]
    apply sum_le_sum
    intro z hz
    have hnon:=prob_nonneg q hq z
    have hN:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hn)
    by_cases h:(∑ i,f (z i).1)=∑ i,f (z i).2
    · have he:standardizedSum g n z=0:=by
        unfold standardizedSum g
        rw [←sum_div,sum_sub_distrib,h,sub_self,zero_div,mul_zero]
      simp [h,he,inv_pos.mpr hN,not_le_of_gt]
    · by_cases h':standardizedSum g n z≤ -(Real.sqrt n)⁻¹
      · have h'':standardizedSum g n z≤0:=h'.trans (neg_nonpos.mpr (inv_nonneg.mpr hN.le))
        simp [h,h',h'']
      · by_cases h'':standardizedSum g n z≤0 <;> simp [h,h',h'',hnon]

theorem product_collision_zero (p E:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hv:0<variance p (fun j=>Real.log |E j|)) (he:∀ i,p i≠0→E i≠0):
    Tendsto (fun n=>∑ w:Fin n→V,∑ v:Fin n→V,
      if (∏ i,E (w i))=(∏ i,E (v i)) then prob p w*prob p v else 0) atTop (𝓝 0) := by
  let f:=logStandard p E
  apply squeeze_zero _ _ (equal_log_word_pair_bound p f hp hs (logStandard_mean p E hs) (logStandard_second p E hv))
  · intro n
    apply sum_nonneg
    intro w hw
    apply sum_nonneg
    intro v hv'
    split_ifs <;> simp [prob_nonneg p hp,mul_nonneg]
  · intro n
    apply sum_le_sum
    intro w hw
    apply sum_le_sum
    intro v hv'
    by_cases h0:prob p w=0
    · simp [h0]
    by_cases h1:prob p v=0
    · simp [h1]
    by_cases h:(∏ i,E (w i))=(∏ i,E (v i))
    · have hw' (i:Fin n):E (w i)≠0:=he _ (Finset.prod_ne_zero_iff.mp h0 i (mem_univ i))
      have hv'' (i:Fin n):E (v i)≠0:=he _ (Finset.prod_ne_zero_iff.mp h1 i (mem_univ i))
      have hlog:=congrArg (fun x:ℝ=>Real.log |x|) h
      rw [Finset.abs_prod,Finset.abs_prod,Real.log_prod (fun i _=>(abs_pos.mpr (hw' i)).ne'),
        Real.log_prod (fun i _=>(abs_pos.mpr (hv'' i)).ne')] at hlog
      have heq:(∑ i,f (w i))=∑ i,f (v i):=by
        unfold f logStandard
        rw [←sum_div,←sum_div,sum_sub_distrib,sum_sub_distrib,hlog]
      simp [h,heq]
    · by_cases h':(∑ i,f (w i))=∑ i,f (v i) <;> simp [h,h',prob_nonneg p hp,mul_nonneg]

#print axioms product_collision_zero
#print axioms equal_log_word_pair_bound
end FractalTimeCLT
