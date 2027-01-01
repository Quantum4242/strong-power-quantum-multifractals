import FractalFiniteInfoEntropyLogMass

noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalDensityMarginals
set_option backward.isDefEq.respectTransparency false
variable {S R:Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R] [Nonempty R]

def logKernelError (C c scale m:ℝ) : ℝ :=
  max (2*C*Real.exp (-scale*m)) (C/(c*Real.exp (scale*m)))

/-- Actual kernel bounds on a concrete opposite log bin for a timing
law with quantitative origin and large-frequency bounds. -/
theorem logBin_kernel_bounds (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:S→ℝ) (F:R→ℝ) (b:R→ℂ) (X:S→ℝ) (Y:R→ℝ)
    (T scale s m l w c C:ℝ) (k:ℕ) (hw:0<w) (hT:0<T) (hscale:0<scale)
    (hc:0<c) (hC:0≤C)
    (hlog:∀ i j,T* |E i| * |F j|=Real.exp (scale*(X i+Y j+s)))
    (hgap:∀ i j,i≠j → c*max |E i| |E j|≤|E i-E j|)
    (hsmall:∀ u,‖timingChar ν u-1‖≤C* |u|)
    (hlarge:∀ u,u≠0 → ‖timingChar ν u‖≤C/|u|)
    (r:Fin (k+2)) (hr:binGood r)
    (hmass:0<partMass b (logBin l w k hw∘Y) r) :
    (∀ i j,localBinClass l w s m r (X i)=0 → localBinClass l w s m r (X j)=0 →
      ‖timingChar (marginalClock ν F (partAmp b (logBin l w k hw∘Y) r)) (T*(E i-E j))-1‖
      ≤logKernelError C c scale m) ∧
    (∀ i j,localBinClass l w s m r (X i)=1 → localBinClass l w s m r (X j)=1 → i≠j →
      ‖timingChar (marginalClock ν F (partAmp b (logBin l w k hw∘Y) r)) (T*(E i-E j))‖
      ≤logKernelError C c scale m) := by
  have herr : 0≤logKernelError C c scale m:=le_trans (by positivity) (le_max_left _ _)
  constructor
  · intro i j hi hj
    apply binKernel_bound ν F b (logBin l w k hw∘Y) r hmass _ _ 1 herr
    intro z hz
    have hz' : logBin l w k hw (Y z)=r:=hz
    have hx : X i+Y z+s≤ -m :=logBin_pair_slow l w s m k hw (X i) (Y z) (by rwa [hz'])
    have hy : X j+Y z+s≤ -m :=logBin_pair_slow l w s m k hw (X j) (Y z) (by rwa [hz'])
    have hEi : T* |E i| * |F z|≤Real.exp (-scale*m) := by
      rw [hlog]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hEj : T* |E j| * |F z|≤Real.exp (-scale*m) := by
      rw [hlog]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have harg : |F z*(T*(E i-E j))| ≤2*Real.exp (-scale*m) := by
      rw [abs_mul,abs_mul,abs_of_pos hT]
      have h:=mul_le_mul_of_nonneg_left (abs_sub (E i) (E j)) (mul_nonneg (abs_nonneg (F z)) hT.le)
      rw [mul_assoc] at h
      nlinarith
    calc
      _≤C* |F z*(T*(E i-E j))| :=hsmall _
      _≤C*(2*Real.exp (-scale*m)):=mul_le_mul_of_nonneg_left harg hC
      _=2*C*Real.exp (-scale*m):=by ring
      _≤logKernelError C c scale m:=le_max_left _ _
  · intro i j hi hj hij
    rw [show ‖timingChar (marginalClock ν F (partAmp b (logBin l w k hw∘Y) r)) (T*(E i-E j))‖=
      ‖timingChar (marginalClock ν F (partAmp b (logBin l w k hw∘Y) r)) (T*(E i-E j))-0‖ by simp]
    apply binKernel_bound ν F b (logBin l w k hw∘Y) r hmass _ _ 0 herr
    intro z hz
    rw [sub_zero]
    have hz' : logBin l w k hw (Y z)=r:=hz
    have hx : m≤X i+Y z+s :=logBin_pair_fast l w s m k hw (X i) (Y z) (by rwa [hz'])
    have hEi : Real.exp (scale*m)≤T* |E i| * |F z| := by
      rw [hlog]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have harg : c*Real.exp (scale*m)≤|F z*(T*(E i-E j))| := by
      rw [abs_mul,abs_mul,abs_of_pos hT]
      have h:=mul_le_mul_of_nonneg_left (hgap i j hij) (mul_nonneg (abs_nonneg (F z)) hT.le)
      have h' := mul_le_mul_of_nonneg_left (le_max_left |E i| |E j|) hc.le
      have h'' := mul_le_mul_of_nonneg_left h' (mul_nonneg (abs_nonneg (F z)) hT.le)
      have h''' := mul_le_mul_of_nonneg_left hEi hc.le
      nlinarith
    have hn : 0 < |F z*(T*(E i-E j))| :=lt_of_lt_of_le (by positivity) harg
    calc
      _≤C/|F z*(T*(E i-E j))| :=hlarge _ (abs_pos.mp hn)
      _≤C/(c*Real.exp (scale*m)):=div_le_div_of_nonneg_left hC (by positivity) harg
      _≤logKernelError C c scale m:=le_max_right _ _

#print axioms logBin_kernel_bounds
end FractalFiniteInfoEntropy
