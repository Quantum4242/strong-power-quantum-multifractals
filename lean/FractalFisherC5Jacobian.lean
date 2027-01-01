import FractalFisherC5

/-! Actual derivatives of the five-cycle phase curve and the Fisher
Gram determinant at every classified flat point. -/
noncomputable section
open Real Set Finset Filter
open scoped Topology
namespace FractalFisher

def c5GradT (t u : ℝ) (j : Fin 5) : ℝ :=
    (-4*c5A j*sin t - 8*c5A j*c5B j*sin (t-u))/25
def c5GradU (t u : ℝ) (j : Fin 5) : ℝ :=
    (-4*c5B j*sin u + 8*c5A j*c5B j*sin (t-u))/25

lemma deriv_t (t u : ℝ) (j : Fin 5) :
    HasDerivAt (fun θ => c5Prob θ u j) (c5GradT t u j) t := by
  have h1 : HasDerivAt (fun θ : ℝ => cos (θ-u)) (-sin (t-u)) t := by
    simpa using ((hasDerivAt_id t).sub_const u).cos
  have h :=
    (((hasDerivAt_const t (1 + 4*(c5A j)^2 + 4*(c5B j)^2)).add
      ((hasDerivAt_cos t).const_mul (4*c5A j))).add
      (hasDerivAt_const t (4*c5B j*cos u))).add (h1.const_mul (8*c5A j*c5B j))
  convert h.div_const 25 using 1 <;> first | rfl | (unfold c5GradT; ring)

lemma deriv_u (t u : ℝ) (j : Fin 5) :
    HasDerivAt (fun θ => c5Prob t θ j) (c5GradU t u j) u := by
  have h1 : HasDerivAt (fun θ : ℝ => cos (t-θ)) (sin (t-u)) u := by
    simpa using ((hasDerivAt_id u).const_sub t).cos
  have h :=
    (((hasDerivAt_const u (1 + 4*(c5A j)^2 + 4*(c5B j)^2)).add
       (hasDerivAt_const u (4*c5A j*cos t))).add
       ((hasDerivAt_cos u).const_mul (4*c5B j))).add (h1.const_mul (8*c5A j*c5B j))
  convert h.div_const 25 using 1 <;> first | rfl | (unfold c5GradU; ring)

def c5g (t:ℝ) : ℝ := 2*sqrt 5*sin t/25

lemma a5_rows (t : ℝ) (ht:cos t=a5) :
    c5GradT t (-t)= ![-2*c5g t,0,c5g t,c5g t,0] ∧
    c5GradU t (-t)= ![2*c5g t,-c5g t,0,0,-c5g t] := by
  have hsin : sin (t+t) = 2*sin t*a5 := by
    rw [show t+t=2*t by ring,sin_two_mul,ht]
  constructor <;> funext j <;> fin_cases j <;>
    simp [c5GradT,c5GradU,c5A,c5B,c5g,hsin,sin_neg] <;>
    simp only [a5,b5] <;>
    nlinarith only [congrArg (fun x=>x*sin t) (sq_sqrt (by norm_num:(0:ℝ)≤5)),
      congrArg (fun x=>x*(sqrt 5*sin t)) (sq_sqrt (by norm_num:(0:ℝ)≤5))]

lemma b5_rows (t : ℝ) (ht:cos t=b5) :
    c5GradT t (-t)= ![2*c5g t,-c5g t,0,0,-c5g t] ∧
    c5GradU t (-t)= ![-2*c5g t,0,c5g t,c5g t,0] := by
  have hsin : sin (t+t) = 2*sin t*b5 := by
    rw [show t+t=2*t by ring,sin_two_mul,ht]
  constructor <;> funext j <;> fin_cases j <;>
    simp [c5GradT,c5GradU,c5A,c5B,c5g,hsin,sin_neg] <;>
    simp only [a5,b5] <;>
    nlinarith only [congrArg (fun x=>x*sin t) (sq_sqrt (by norm_num:(0:ℝ)≤5)),
      congrArg (fun x=>x*(sqrt 5*sin t)) (sq_sqrt (by norm_num:(0:ℝ)≤5))]

def c5FisherDet (t u : ℝ) : ℝ :=
    (5 * ∑ j, (c5GradT t u j)^2)*(5 * ∑ j, (c5GradU t u j)^2) -
      (5 * ∑ j, c5GradT t u j*c5GradU t u j)^2

theorem c5_fisher_det (t : ℝ) (ht : cos t=a5 ∨ cos t=b5) :
    c5FisherDet t (-t) = 500*(c5g t)^4 := by
  rcases ht with ha|hb
  · obtain ⟨h1,h2⟩:=a5_rows t ha
    rw [c5FisherDet,h1,h2]
    simp [Fin.sum_univ_succ]
    ring
  · obtain ⟨h1,h2⟩:=b5_rows t hb
    rw [c5FisherDet,h1,h2]
    simp [Fin.sum_univ_succ]
    ring

theorem c5_fisher_sqrt_det (t : ℝ) (ht : cos t=a5 ∨ cos t=b5) :
    sqrt (c5FisherDet t (-t)) = 8*sqrt 5/25 * sin t^2 := by
  rw [c5_fisher_det t ht]
  have h5 := sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hg : (c5g t)^2 = (4/125)*sin t^2 := by
    unfold c5g
    nlinarith only [congrArg (fun x=>x*sin t^2) h5]
  rw [show (c5g t)^4=((c5g t)^2)^2 by ring,hg]
  rw [show (500:ℝ)*((4/125)*sin t^2)^2 =
      (8*sqrt 5/25 * sin t^2)^2 by
    nlinarith only [congrArg (fun x=>x*sin t^4) h5]]
  rw [sqrt_sq]
  positivity

#print axioms deriv_t
#print axioms deriv_u
#print axioms c5_fisher_det
#print axioms c5_fisher_sqrt_det
end FractalFisher
