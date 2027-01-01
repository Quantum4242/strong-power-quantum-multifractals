import FractalLatentEntropy
import FractalPairEntropy
import FractalShannon

noncomputable section
open Classical Finset MeasureTheory Filter FractalEntropyFinite FractalSwitch
open scoped Topology BigOperators
set_option maxHeartbeats 800000
namespace FractalLatent

def exactEntropy : ℝ := 4*Real.log 2-5/4*Real.log 3-1/2

lemma entropy_midpoint_bound {W:Type*} [Fintype W] (p q:W→ℝ) (hp:∀ w,0≤p w) (hq:∀ w,0≤q w)
    (hp1:∑ w,p w=1) (hq1:∑ w,q w=1) :
    |entropy (fun w=>(p w+q w)/2)-(entropy p+entropy q)/2|≤Real.log 2 := by
  have hS:(∑ w:W,(p w+q w))=2 := by rw [sum_add_distrib,hp1,hq1]; norm_num
  have hs:=entropy_scale (fun w=>p w+q w) (1/2)
  rw [hS] at hs
  simp only [Real.negMulLog_def,Real.log_div (by norm_num: (1:ℝ)≠0) (by norm_num: (2:ℝ)≠0),Real.log_one,zero_sub] at hs
  have hs' : entropy (fun w=>(p w+q w)/2)=Real.log 2+entropy (fun w=>p w+q w)/2 := by
    have he:(fun w=>(p w+q w)/2)=(fun w=>(1/2:ℝ)*(p w+q w)) := by funext w; ring
    rw [he,hs]; ring
  have hlow:entropy (fun w=>p w+q w)≤entropy p+entropy q := by
    unfold entropy
    rw [←sum_add_distrib]
    exact sum_le_sum fun w _=>FractalPairEntropy.entropy_pair_lower _ _ (hp w) (hq w)
  have hup:entropy p+entropy q≤entropy (fun w=>p w+q w)+2*Real.log 2 := by
    unfold entropy
    rw [←sum_add_distrib]
    calc
      _≤∑ w:W,(Real.negMulLog (p w+q w)+(p w+q w)*Real.log 2):=
        sum_le_sum fun w _=>FractalPairEntropy.entropy_pair_upper _ _ (hp w) (hq w)
      _=_:=by rw [sum_add_distrib,←sum_mul,hS]
  rw [hs',abs_le]
  constructor <;> linarith [Real.log_nonneg (by norm_num: (1:ℝ)≤2)]

def component (d:Fin 4) (n:ℕ): (Fin n→Fin 4)→ℝ :=
  FractalMixture.mixture circleLaw (latent d)

lemma component_nonneg (d:Fin 4) (n:ℕ) (y:Fin n→Fin 4):0≤component d n y :=
  FractalTypes.mixture_nonneg_general circleLaw (latent d) (latent_nonneg d) y

lemma component_sum (d:Fin 4) (n:ℕ):∑ y:Fin n→Fin 4,component d n y=1 := by
  unfold component
  have hi : @Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>propDecidable (a=b))
        inferInstance (fun _=>inferInstance) =
        @Pi.instFintype (Fin n) (fun _=>Fin 4) (instDecidableEqFin n)
        inferInstance (fun _=>inferInstance) := Subsingleton.elim _ _
  rw [←hi]
  exact FractalMixture.mixture_sum_one (K:=Fin n) circleLaw (latent d) (fun v=>(latent_continuous d v).measurable) (latent_nonneg d) (latent_sum d)

lemma component_entropy_bound (d:Fin 4) (n:ℕ):
    |entropy (component d n)-(n:ℝ)*exactEntropy|≤4*Real.log (n+1) := by
  have h:=FractalShannon.mixture_entropy_error circleLaw (latent d) (latent_nonneg d) (latent_sum d) (latent_continuous d) n
  rw [exact_c4_entropy] at h
  simpa [component,exactEntropy] using h

theorem actual_c4_entropy_bound (d:Fin 4) (n:ℕ):
    |entropy (P (fun _:Fin n=>d))-(n:ℝ)*exactEntropy|≤4*Real.log (n+1)+Real.log 2 := by
  have he:P (fun _:Fin n=>d)=(fun y=>(component d n y+component (move false d) n y)/2) := by
    funext y
    rw [c4_mixture]
    rfl
  rw [he]
  have h:=entropy_midpoint_bound (component d n) (component (move false d) n)
    (component_nonneg d n) (component_nonneg (move false d) n)
    (component_sum d n) (component_sum (move false d) n)
  have h1:=component_entropy_bound d n
  have h2:=component_entropy_bound (move false d) n
  rw [abs_le] at h h1 h2 ⊢
  constructor <;> linarith

theorem actual_c4_entropy_rate (d:Fin 4):
    Tendsto (fun n:ℕ=>entropy (P (fun _:Fin n=>d))/(n:ℝ)) atTop (𝓝 exactEntropy) := by
  have hlogdiv:Tendsto (fun n:ℕ=>Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsmall:Tendsto (fun n:ℕ=>5*(Real.log 2/(n:ℝ))+4*(Real.log (n:ℝ)/(n:ℝ))) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using ((hinv.const_mul (Real.log 2)).const_mul 5).add (hlogdiv.const_mul 4)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hsmall ε hε,eventually_gt_atTop (0:ℕ)] with n hsmalln hn
  have hnp:0<(n:ℝ):=by positivity
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn
  have hh:Real.log ((n:ℝ)+1)≤Real.log 2+Real.log (n:ℝ):=by
    rw [←Real.log_mul (by norm_num) hnp.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  rw [Real.dist_eq,←mul_div_cancel_right₀ exactEntropy hnp.ne',←sub_div,abs_div,abs_of_pos hnp,mul_comm exactEntropy (n:ℝ)]
  have hb := div_le_div_of_nonneg_right (actual_c4_entropy_bound d n) hnp.le
  have hc := div_le_div_of_nonneg_right (show 4*Real.log ((n:ℝ)+1)+Real.log 2≤5*Real.log 2+4*Real.log (n:ℝ) by linarith) hnp.le
  rw [Real.dist_eq,sub_zero,abs_lt] at hsmalln
  apply hb.trans_lt
  apply hc.trans_lt
  calc
    _=5*(Real.log 2/(n:ℝ))+4*(Real.log (n:ℝ)/(n:ℝ)):=by ring
    _<ε:=hsmalln.2

theorem actual_c4_shannon_dimension (d:Fin 4):
    Tendsto (fun n:ℕ=>entropy (P (fun _:Fin n=>d))/(n*Real.log 4)) atTop (𝓝 (exactEntropy/Real.log 4)) := by
  convert (actual_c4_entropy_rate d).div_const (Real.log 4) using 1 <;> ext n <;> rw [div_div]

#print axioms actual_c4_entropy_bound
#print axioms actual_c4_entropy_rate
#print axioms actual_c4_shannon_dimension
end FractalLatent
