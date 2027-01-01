import FractalIIDMoments
import FractalSignedLattice

/-! A lower polynomial collision bound follows from the lattice entropy
upper bound; it does not require the Gaussian local limit theorem. -/
noncomputable section
open Finset Classical
open scoped BigOperators
namespace FractalCollisionEntropy
open FractalDensitySpectrum FractalInformationBounds FractalEntropyFinite FractalIIDMoments
variable {S W:Type*} [Fintype S] [DecidableEq S] [Fintype W] [DecidableEq W]

theorem group_collision_expansion (E:S→W) (a:S→ℂ) :
    collision (groupMass E a)=
    ∑ i,∑ j,if E i=E j then Complex.normSq (a i)*Complex.normSq (a j) else 0 := by
  unfold collision groupMass
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single (E i)]
  · by_cases h:E i=E j
    · simp [h]
    · simp [h,Ne.symm h]
  · intro k hk hki
    simp [Ne.symm hki]
  · simp

theorem collision_lower_from_entropy (p:W→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (B:ℝ) (h:entropy p≤B) :
    Real.exp (-B)≤collision p := by
  have hc:=collision_pos p hp hs
  have hh:=collision_entropy_lower p hp hs
  have he: -B≤Real.log (collision p):=by linarith
  simpa [Real.exp_log hc] using Real.exp_le_exp.mpr he

section IID
open FractalEmpirical
variable {V K A:Type*} [Fintype V] [DecidableEq V] [Fintype K] [Fintype A] [Nonempty A]
variable {r:ℕ}

/-- For labeled iid spectral words, the exact grouped collision probability
has a uniform lower bound c(n+1)^(-r/2). The constant is explicit and
independent of the depth or the number of energy classes. -/
theorem iid_grouped_collision_lower [Nonempty W] (b:V→ℂ) (hb:∑ v,Complex.normSq (b v)=1)
    (E:(K→V)→W) (z:W→Fin r→ℤ) (s:W→A)
    (hlabel:Function.Injective (fun w=>(s w,z w))) (a:V→Fin r→ℤ)
    (ha:∀ w k,z (E w) k=intLabelSum (fun v=>a v k) w) :
    Real.exp (-(Real.log (Fintype.card A:ℝ)+
      r*(Real.log 3+Real.sqrt (1+∑ k,variance (fun v=>Complex.normSq (b v)) (fun v=>(a v k:ℝ)))))) *
    ((Fintype.card K:ℝ)+1)^(-(r:ℝ)/2) ≤ collision (groupMass E (wordAmp b)) := by
  let N:ℝ:=(Fintype.card K:ℝ)+1
  let C:ℝ:=Real.log (Fintype.card A:ℝ)+
      r*(Real.log 3+Real.sqrt (1+∑ k,variance (fun v=>Complex.normSq (b v)) (fun v=>(a v k:ℝ))))
  have hN:0<N:=by dsimp [N]; positivity
  have h:=iid_dephase_entropy_log_explicit b hb E z s hlabel a ha
  rw [dephase_entropy] at h
  have hB : entropy (groupMass E (wordAmp b))≤(r:ℝ)/2*Real.log N+C := by
    dsimp [N,C]
    linarith
  have hcol:=collision_lower_from_entropy (groupMass E (wordAmp b))
    (groupMass_nonneg E (wordAmp b)) ((groupMass_sum E (wordAmp b)).trans (wordAmp_normalized b hb))
    ((r:ℝ)/2*Real.log N+C) hB
  change Real.exp (-C)*N^(-(r:ℝ)/2)≤_
  calc
    _=Real.exp (-((r:ℝ)/2*Real.log N+C)):=by
      rw [Real.rpow_def_of_pos hN,←Real.exp_add]
      congr 1; ring
    _≤_:=hcol

theorem iid_energy_collision_expansion (E:(K→V)→W) (b:V→ℂ) :
    collision (groupMass E (wordAmp b))=
      ∑ u:K→V,∑ v:K→V,if E u=E v then
        prob (fun i=>Complex.normSq (b i)) u*prob (fun i=>Complex.normSq (b i)) v else 0 := by
  rw [group_collision_expansion]
  simp_rw [wordAmp_normSq]
end IID

#print axioms group_collision_expansion
#print axioms collision_lower_from_entropy
#print axioms iid_grouped_collision_lower
#print axioms iid_energy_collision_expansion

section Signed
open FractalSignedLattice FractalLatticeMoment FractalEmpirical FractalRankReturn FractalRowLimit
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V] {r:ℕ}

def collisionConstant (p:V→ℝ) (a:V→Label r) : ℝ :=
    Real.log 2+r*(Real.log 3+Real.sqrt (1+∑ k,variance p (fun v=>((a v).2 k:ℝ))))

/-- Exact signed lattice collision probabilities admit a lower bound
with the dimension-dependent power n^(-r/2), without assuming a local
limit theorem or nondegeneracy. -/
theorem signed_collision_poly_lower (p:V→ℝ) (a:V→Label r) (n:ℕ)
    (hp:∀ i,0≤p i) (hs:∑ i,p i=1):
    Real.exp (-collisionConstant p a)*((n:ℝ)+1)^(-(r:ℝ)/2) ≤ signedCollision p a n := by
  classical
  let L:Finset (Label r):=univ.image (fun u:Fin n→V=>labelSum a u)
  let T:= {l:Label r // l∈L}
  let E: (Fin n→V)→T:=fun u=>⟨labelSum a u,mem_image.mpr ⟨u,mem_univ _,rfl⟩⟩
  haveI : Nonempty T := ⟨E (fun _=>Classical.choice (inferInstance:Nonempty V))⟩
  let z:T→Fin r→ℤ:=fun i=>i.1.2
  let s:T→ZMod 2:=fun i=>i.1.1
  have hlabel:Function.Injective (fun i:T=>(s i,z i)):=by
    intro i j h
    apply Subtype.ext
    exact h
  have ha:∀ u k,z (E u) k=intLabelSum (fun v=>(a v).2 k) u:=by
    intro u k
    simp [z,E,labelSum,intLabelSum,Prod.snd_sum,Finset.sum_apply]
  let b:V→ℂ:=fun i=>(Real.sqrt (p i):ℂ)
  have hb (i:V):Complex.normSq (b i)=p i:=by simp [b,Complex.normSq_ofReal,Real.mul_self_sqrt (hp i)]
  have hbs:∑ i,Complex.normSq (b i)=1:=by simp_rw [hb]; exact hs
  have h:=iid_grouped_collision_lower (K:=Fin n) b hbs E z s hlabel (fun v=>(a v).2) ha
  rw [iid_energy_collision_expansion] at h
  simp_rw [hb] at h
  simp only [Fintype.card_fin,ZMod.card] at h
  unfold collisionConstant signedCollision
  apply h.trans_eq
  have he (u v:Fin n→V):E u=E v↔labelSum a u=labelSum a v:=Subtype.ext_iff
  simp_rw [he]
  simp only [prob,wordWeight]
  congr 2
  · exact Subsingleton.elim _ _
  · funext u
    congr 2
    · exact Subsingleton.elim _ _

/-- The certified collision lower bound transfers to the actual repeated
Cesàro return, preserving the coherent zero-energy sector and allowing a
common nonzero spectral factor. -/
theorem actual_signed_return_lower (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:0<weight B hB x) (a:V→Label r)
    (f:Multiplicative (Label r)→*ℝ) (hf:Function.Injective f) (c:ℝ) (hc:c≠0)
    (ha:∀ i,visibleLaw B hB x i≠0→hB.eigenvalues i=c*f (Multiplicative.ofAdd (a i)))
    (n:ℕ):
    (1-weight B hB x^n)^2+weight B hB x^(2*n) *
      (Real.exp (-collisionConstant (visibleLaw B hB x) a)*((n:ℝ)+1)^(-(r:ℝ)/2)) ≤
      row B hB (fun _:Fin n=>x) (fun _=>x) := by
  rw [repeated_return_collision B hB x hw n]
  have h:=signed_collision_poly_lower (visibleLaw B hB x) a n
    (visibleLaw_nonneg B hB x) (visibleLaw_sum B hB x hw)
  rw [signedCollision_product _ _ _ f hf c hc ha] at h
  have hh: (∑ u:Fin n→V,∑ v:Fin n→V,
      if (∏ i,hB.eigenvalues (u i))=(∏ i,hB.eigenvalues (v i)) then
        wordWeight (visibleLaw B hB x) u*wordWeight (visibleLaw B hB x) v else 0)
        = collisionProb B hB x n :=rfl
  rw [hh] at h
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (pow_nonneg hw.le (2*n))) _

end Signed
#print axioms signed_collision_poly_lower
#print axioms actual_signed_return_lower
end FractalCollisionEntropy
