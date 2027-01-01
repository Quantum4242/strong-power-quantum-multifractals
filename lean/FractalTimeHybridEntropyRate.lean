import FractalTimeFastEntropy
import FractalTimeCriticalSlowEntropy
import FractalTimeEntropyTransfer

/-! The slow coherent contribution has vanishing entropy per site, and
combining its subprobability with the fast sector costs at most log 2.
This closes the hybrid Shannon rate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalIIDMoments FractalEntropyFinite FractalHaar FractalEmpirical
variable {V:Type*} [Fintype V] [DecidableEq V]

lemma negMulLog_mix_gap (a b:ℝ) (ha:0≤a) (hb:0≤b) :
    0≤negMulLog a+negMulLog b-negMulLog (a+b) ∧
    negMulLog a+negMulLog b-negMulLog (a+b)≤(a+b)*log 2 := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h|h
  · have ha0:a=0:=by linarith
    have hb0:b=0:=by linarith
    simp [ha0,hb0]
  · let p:Fin 2→ℝ:= ![a/(a+b),b/(a+b)]
    have hp:∀ i,0≤p i:=by intro i; fin_cases i <;> simp [p] <;> positivity
    have hs:∑ i,p i=1:=by
      simp [p,Fin.sum_univ_succ,←add_div,h.ne']
    have hp1(i:Fin 2):p i≤1:= by
      rw [←hs]
      exact single_le_sum (fun i _=>hp i) (mem_univ i)
    have he := entropy_le_log_card p hp hs
    have hn := entropy_nonneg p hp hp1
    have hscale := entropy_scale p (a+b)
    have hsc : (fun i=>(a+b)*p i) = (![a,b]:Fin 2→ℝ):=by
      funext i
      fin_cases i <;> simp [p,h.ne'] <;> field_simp
    rw [hsc,hs,one_mul] at hscale
    have heq : negMulLog a+negMulLog b-negMulLog (a+b)=(a+b)*entropy p := by
      unfold entropy at hscale ⊢
      simp [Fin.sum_univ_succ] at hscale ⊢
      linarith
    rw [heq]
    refine ⟨mul_nonneg h.le hn,?_⟩
    simpa using mul_le_mul_of_nonneg_left he h.le

lemma entropy_mix_gap {W:Type*} [Fintype W] (p q:W→ℝ)
    (hp:∀ w,0≤p w) (hq:∀ w,0≤q w) (hs:∑ w,(p w+q w)≤1):
    0≤entropy p+entropy q-entropy (fun w=>p w+q w) ∧
      entropy p+entropy q-entropy (fun w=>p w+q w)≤log 2 := by
  unfold entropy
  rw [←sum_add_distrib,←sum_sub_distrib]
  constructor
  · exact sum_nonneg fun w _=>(negMulLog_mix_gap (p w) (q w) (hp w) (hq w)).1
  · have h:=sum_le_sum (fun w (_:w∈univ)=>(negMulLog_mix_gap (p w) (q w) (hp w) (hq w)).2)
    rw [←sum_mul] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right hs (log_nonneg (by norm_num: (1:ℝ)≤2)))

def slowWord (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (n:ℕ) (y:Fin n→V):ℝ :=
  Complex.normSq (coherentWord U x (criticalCut (fun i=>Complex.normSq (U x i)) E c s n) y)

lemma hybrid_word_eq (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ) (y:Fin n→V):
    hybridPosition U x E c s n y=slowWord U x E c s n y+fastWord U x E c s n y := by
  unfold hybridPosition hybridProb slowWord fastWord sectorProb
  rw [wordGroup_mask]
  rfl

lemma hybrid_mass_le (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1) (n:ℕ) (hn:0<n):
    ∑ y:Fin n→V, (slowWord U x E c s n y+fastWord U x E c s n y)≤1 := by
  let p : V→ℝ:=fun i=>Complex.normSq (U x i)
  unfold slowWord fastWord
  rw [sum_add_distrib]
  have h1:=coherentWord_mass U hU x (criticalCut p E c s n)
  have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ =
    (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  rw [hf] at h1
  rw [h1,sectorProb_mass U hU]
  rw [←sum_add_distrib]
  have hs : ∑ w:Fin n→V,prob p w=1 := by
    unfold prob
    rw [←Fintype.prod_sum (fun (_:Fin n) (i:V)=>p i)]
    simp [p,hu]
  rw [←hs]
  apply sum_le_sum
  intro w _
  have hdisj:=slow_fast_disjoint p E c s n hn (energyLabelOf E n w)
  have hslow : criticalCut p E c s n w ↔ slowLabel p E c s n (energyLabelOf E n w):=Iff.rfl
  change (if criticalCut p E c s n w then prob p w else 0)+
    (if fastLabel p E c s n (energyLabelOf E n w) then prob p w else 0)≤prob p w
  by_cases h:criticalCut p E c s n w
  · have hn':¬fastLabel p E c s n (energyLabelOf E n w):=fun h'=>hdisj ⟨hslow.mp h,h'⟩
    simp [h,hn']
  · by_cases hn':fastLabel p E c s n (energyLabelOf E n w)
    · simp [h,hn']
    · simp [h,hn',prob_nonneg p (fun i=>Complex.normSq_nonneg (U x i)) w]

theorem hybrid_shannon_rate [Nonempty V] (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hE:∀ i,E i≠0) (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ k,0<c k) (s:ℝ) :
    Tendsto (fun n=>entropy (hybridPosition U x E c s n)/(n:ℝ)) atTop
      (𝓝 ((1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*∫ g,entropy (phaseProb U x E g) ∂μ E)) := by
  let q:=slowWord U x E c s
  let r:=fastWord U x E c s
  have hs : Tendsto (fun n=>entropy (q n)/(n:ℝ)) atTop (𝓝 0) :=
    critical_slow_entropy_zero U hU x E c s hu hv hc (fun i _=>hE i)
  have hf:=fast_shannon_rate U hU x E hE hu hv c hc s
  have ht:=hs.add hf
  simp only [zero_add] at ht
  have herr : Tendsto (fun n=>dist (entropy (q n)/(n:ℝ)+entropy (r n)/(n:ℝ))
      (entropy (hybridPosition U x E c s n)/(n:ℝ))) atTop (𝓝 0) := by
    have hsmall : Tendsto (fun n:ℕ=>Real.log 2/(n:ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (Real.log 2)
    apply squeeze_zero' (Eventually.of_forall fun n=>dist_nonneg) _ hsmall
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hh := entropy_mix_gap (q n) (r n) (fun _=>Complex.normSq_nonneg _) (fastWord_nonneg U x E c s n)
      (hybrid_mass_le U hU x E c s hu n hn)
    have he : hybridPosition U x E c s n = fun y=>q n y+r n y := funext (hybrid_word_eq U x E c s n)
    rw [Real.dist_eq,he,←add_div,←sub_div,abs_div,abs_of_nonneg hh.1,abs_of_nonneg (show (0:ℝ)≤n from Nat.cast_nonneg n)]
    exact div_le_div_of_nonneg_right hh.2 (Nat.cast_nonneg _)
  exact ht.congr_dist herr

#print axioms negMulLog_mix_gap
#print axioms entropy_mix_gap
#print axioms hybrid_shannon_rate
end FractalTimeGrouping
