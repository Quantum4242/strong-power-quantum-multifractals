import FractalFiniteInfoScaledCLT

/-! Subblock CLTs and the complete four-normal purity formula for finite
product spectra. The only arithmetic premises are relative separation
and collision decay, obtained from the paper's earlier spectral theory. -/
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped Topology
namespace FractalFiniteInfo
open FractalPhysical FractalIIDMoments FractalEmpirical
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {V:Type*} [Fintype V] [DecidableEq V]

lemma wordAmp_sum (b:V→ℂ) (hb:∑ i,Complex.normSq (b i)=1) (k:ℕ) :
    ∑ w:Fin k→V,Complex.normSq (wordAmp b w)=1 := by
  simp_rw [wordAmp_normSq]
  unfold prob
  rw [←Fintype.prod_sum (fun (_:Fin k) i=>Complex.normSq (b i))]
  simp [hb]

theorem blockLogProb_CLT (E:V→ℝ) (b:V→ℂ) (m s:ℝ) (scale:ℕ→ℝ)
    (depth:ℕ→ℕ) (c:ℝ) (hE:∀ i,E i≠0) (hs:0<s)
    (hn:∀ n,0<scale n) (hb:∑ i,Complex.normSq (b i)=1)
    (h0:∑ i,Complex.normSq (b i)*((logMagnitude (E i)-m)/s)=0)
    (h1:∑ i,Complex.normSq (b i)*((logMagnitude (E i)-m)/s)^2=1)
    (hdepth:Tendsto depth atTop atTop)
    (hc:Tendsto (fun n=>s*Real.sqrt (depth n:ℝ)/scale n) atTop (𝓝 c)) :
    Tendsto (fun n=>specProb
      (fun u:Fin (depth n)→V=>Complex.normSq (wordAmp b u))
      (normLog (energy E) ((depth n:ℝ)*m) (scale n))
      (fun _=>Complex.normSq_nonneg _) (wordAmp_sum b hb (depth n))) atTop
        (𝓝 (scaledProb stdGauss c)) := by
  have h:=subblock_CLT (fun i=>Complex.normSq (b i))
    (fun i=>(logMagnitude (E i)-m)/s) (fun _=>Complex.normSq_nonneg _) hb
    h0 h1 depth _ c hdepth hc
  refine h.congr fun n=>?_
  apply Subtype.ext
  have he : (fun u:Fin (depth n)→V=>
      (s*Real.sqrt (depth n:ℝ)/scale n)*FractalTimeCLT.standardizedSum
        (fun i=>(logMagnitude (E i)-m)/s) (depth n) u) =
        normLog (energy E) ((depth n:ℝ)*m) (scale n) :=
    funext (fun u=>(normLog_word E hE m s (scale n) hs.ne' (hn n).ne' (depth n) u).symm)
  have hw:prob (K:=Fin (depth n)) (fun i=>Complex.normSq (b i)) =
      fun u=>Complex.normSq (wordAmp b u) :=
    funext (fun u=>(wordAmp_normSq b u).symm)
  change atomMeasure _ _ = atomMeasure _ _
  rw [hw,he]

theorem strongWordPurity_profile
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (E:V→ℝ) (b:V→ℂ) (m s:ℝ) (scale c d:ℕ→ℝ) (a zdepth:ℕ→ℕ)
    (α β z:ℝ) (hβ:β≠0)
    (hE:∀ i,E i≠0) (hs:0<s)
    (hn:∀ n,0<scale n) (hb:∑ i,Complex.normSq (b i)=1)
    (h0:∑ i,Complex.normSq (b i)*((logMagnitude (E i)-m)/s)=0)
    (h1:∑ i,Complex.normSq (b i)*((logMagnitude (E i)-m)/s)^2=1)
    (hdepthA:Tendsto a atTop atTop) (hdepthB:Tendsto zdepth atTop atTop)
    (hcutA:Tendsto (fun n=>s*Real.sqrt (a n:ℝ)/scale n) atTop (𝓝 α))
    (hcutB:Tendsto (fun n=>s*Real.sqrt (zdepth n:ℝ)/scale n) atTop (𝓝 β))
    (hc:∀ n,0<c n) (hd:∀ n,0<d n) (hscale:Tendsto scale atTop atTop)
    (hgapE:∀ n (i j:Fin (a n)→V),energy E i≠energy E j→
      c n*max |energy E i| |energy E j|≤|energy E i-energy E j|)
    (hgapF:∀ n (i j:Fin (zdepth n)→V),energy E i≠energy E j→
      d n*max |energy E i| |energy E j|≤|energy E i-energy E j|)
    (herr:Tendsto (fun n=>(2*Real.log 2+|Real.log (c n)|+|Real.log (d n)|)/scale n) atTop (𝓝 0))
    (hcollA:Tendsto (fun n=>collisionProb (energy (K:=Fin (a n)) E) (wordAmp b)) atTop (𝓝 0))
    (hcollB:Tendsto (fun n=>collisionProb (energy (K:=Fin (zdepth n)) E) (wordAmp b)) atTop (𝓝 0)) :
    Tendsto (fun n=>observedPurity ν (energy (K:=Fin (a n)) E) (energy (K:=Fin (zdepth n)) E)
      (wordAmp b) (wordAmp b) (Real.exp ((a n:ℝ)*m+(zdepth n:ℝ)*m+z*scale n))) atTop
      (𝓝 (survival (sumMinLaw (scaledProb stdGauss α) (scaledProb stdGauss β)) z:ℂ)) := by
  letI:=scaledGauss_atomless β hβ
  exact observedPurity_block_profile ν hac
    (fun n=>energy (K:=Fin (a n)) E) (fun n=>energy (K:=Fin (zdepth n)) E)
    (fun _=>wordAmp b) (fun _=>wordAmp b)
    (fun n=>(a n:ℝ)*m) (fun n=>(zdepth n:ℝ)*m) scale c d z
    (scaledProb stdGauss α) (scaledProb stdGauss β)
    (fun n=>wordAmp_sum b hb (a n)) (fun n=>wordAmp_sum b hb (zdepth n))
    (fun n w=>Finset.prod_ne_zero_iff.mpr fun i _=>hE _) (fun n w=>Finset.prod_ne_zero_iff.mpr fun i _=>hE _)
    hc hd hn hscale hgapE hgapF herr hcollA hcollB
    (blockLogProb_CLT E b m s scale a α hE hs hn hb h0 h1 hdepthA hcutA)
    (blockLogProb_CLT E b m s scale zdepth β hE hs hn hb h0 h1 hdepthB hcutB)

#print axioms blockLogProb_CLT
#print axioms strongWordPurity_profile
end FractalFiniteInfo
