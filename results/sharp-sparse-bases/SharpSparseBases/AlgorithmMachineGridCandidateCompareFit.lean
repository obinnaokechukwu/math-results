module
public import SharpSparseBases.AlgorithmMachineGridSourceMasterBound
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open GridJobs GridOnline GridJobIteration
variable {d a R N:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
theorem source_cross_fit (F:Finset (GridCell (Fin R) (Fin N) Z)) (S T:GridSupports Z b)
    (baseS:SupportAssignment S) (baseT:SupportAssignment T) (B RT p c w:ℕ)
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (hB:B≤2^c) (hRT:RT≤2^c) (hS:∀s,(S s).card≤2^p) (hT:∀s,(T s).card≤2^p)
    (hscore:scoreWidth (allJobs b R N a hr hw hc).length (p*(2*(a+1)*d)+c)+1≤w):
    let s:=prefixState F S baseS B RT hr hw hc (d+2)
    let t:=prefixState F T baseT B RT hr hw hc (d+2)
    s.pos+t.neg<2^w ∧ t.pos+s.neg<2^w:=by
  dsimp only
  rw [prefixState_final,prefixState_final]
  let qs:=allJobs b R N a hr hw hc
  let L:=p*(2*(a+1)*d)+c
  let w0:=scoreWidth qs.length L
  have hS':=((raw_source_prefix F S baseS B RT p c hB hRT hS qs qs.length le_rfl qs.length).2)
  have hT':=((raw_source_prefix F T baseT B RT p c hB hRT hT qs qs.length le_rfl qs.length).2)
  rw [List.take_of_length_le le_rfl] at hS' hT'
  change _<2^w0 ∧ _<2^w0 ∧ _<2^w0 at hS' hT'
  have hp:2^w0+2^w0≤2^w:=by
    calc
      _=2^(w0+1):=by rw [pow_succ];omega
      _≤_:=Nat.pow_le_pow_right (by decide) hscore
  change ((qs.map (rawAtom F S baseS B RT)).foldl step zero).pos+((qs.map (rawAtom F T baseT B RT)).foldl step zero).neg<2^w ∧ ((qs.map (rawAtom F T baseT B RT)).foldl step zero).pos+((qs.map (rawAtom F S baseS B RT)).foldl step zero).neg<2^w
  exact ⟨by omega,by omega⟩
theorem global_compare_width
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (rawSize:ℕ) (hR:R≤rawGridBound d rawSize) (hN:N≤rawGridBound d rawSize)
    (hT:(∏ i,b i)≤rawGridBound d rawSize):
    let U:=rawGridBound d rawSize
    let p:=U^(a+2)
    scoreWidth (allJobs b R N a hr hw hc).length (p*(2*(a+1)*d)+p)+1≤gridRawWord d a rawSize:=by
  intro U p
  have hu:0<U:=rawGridBound_pos d rawSize
  have hJ:=allJobs_majorant hr hw hc U hu hR hN hT
  have hL:p*(2*(a+1)*d)+p=gridLocalWidth d a U:=by unfold p gridLocalWidth;ring
  rw [hL]
  have hh:=scoreWidth_mono hJ (Nat.le_refl (gridLocalWidth d a U))
  unfold gridRawWord
  change scoreWidth (allJobs b R N a hr hw hc).length (gridLocalWidth d a U)+1≤scoreWidth (gridJobMajorant d a U) (gridLocalWidth d a U)+_
  omega
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
