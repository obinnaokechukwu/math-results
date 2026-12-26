module
public import SharpSparseBases.AlgorithmMachineGridChooseLimits
public import SharpSparseBases.AlgorithmMachineGridChooseTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPrep
open GridJobs GridCandidateMaster GridDynamicOwners
def sampleA (d:ℕ):ℕ:=8*(d+2)
def sampleT {d:ℕ} (b:Fin d→ℕ) (r:ℕ):ℕ:=r*∏ i,b i
def sampleB {d:ℕ} (b:Fin d→ℕ) (r globalN:ℕ):ℕ:=(sampleT b r/(2*ceilRoot (4*(d+2)) globalN))^(sampleA d)
def sampleRT {d:ℕ} (b:Fin d→ℕ) (R r:ℕ):ℕ:=R*sampleT b r
theorem sample_coeff_bounds {d:ℕ} (b:Fin d→ℕ) (R r globalN m S:ℕ)
    (hm:m≤S) (hr:r≤m) (hb:∀i,b i≤r) (hR:R≤rawGridBound d S):
    sampleB b r globalN≤(rawGridBound d S)^(sampleA d+2) ∧
    sampleRT b R r≤(rawGridBound d S)^(sampleA d+2):=by
  obtain ⟨_,ht⟩:=sourceT_bound b hm hr hb
  have hU:=rawGridBound_pos d S
  refine ⟨?_,?_⟩
  · calc sampleB b r globalN≤(sampleT b r)^(sampleA d):=Nat.pow_le_pow_left (Nat.div_le_self _ _) _
         _≤(rawGridBound d S)^(sampleA d):=Nat.pow_le_pow_left ht _
         _≤_:=Nat.pow_le_pow_right hU (by omega)
  · calc sampleRT b R r≤rawGridBound d S*rawGridBound d S:=Nat.mul_le_mul hR ht
         _=(rawGridBound d S)^2:=by ring
         _≤_:=Nat.pow_le_pow_right hU (by omega)
noncomputable def sampledLimits {d:ℕ} (b sizes:Fin d→ℕ) (R N r globalN m S w:ℕ)
    (hR:0<R) (hN:0<N) (hb:∀i,0<b i) (hs:∀i,0<sizes i)
    (hm:m≤S) (hr:r≤m) (hbr:∀i,b i≤r)
    (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN) (hNg:N≤globalN) (hsg:∀i,sizes i≤globalN)
    (hw:gridRawWord d (sampleA d) S≤w):Limits b sizes R N (sampleA d):=by
  obtain ⟨hmU,hgU⟩:=bounded_raw_sizes d S m globalN hm hg
  obtain ⟨ht,_⟩:=sourceT_bound b hm hr hbr
  have hrU:=hRg.trans hgU
  obtain ⟨hB,hRT⟩:=sample_coeff_bounds b R r globalN m S hm hr hbr hrU
  exact sourceLimits b sizes R N (sampleA d) S w (sampleB b r globalN) (sampleRT b R r)
    (by unfold sampleA;omega) hR hN hb hs hrU (hNg.trans hgU)
    (fun i=>(hbr i).trans (hr.trans hmU)) (fun i=>(hsg i).trans hgU) ht hB hRT hw
end SharpSparseBases.Algorithm.Binary.GridPrep
