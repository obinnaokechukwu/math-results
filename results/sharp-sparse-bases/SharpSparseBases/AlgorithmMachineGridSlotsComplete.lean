module
public import SharpSparseBases.AlgorithmMachineGridSlotsOuterRun
public import SharpSparseBases.AlgorithmMachineGridSlotsDecode
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSlotsLoop
open Turing ConditionalTM2 GridCandidateMaster GridDynamicOwners GridJobs GridOnline GridSupportLookup GridJobIteration
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
def gridClockP (d a U w:ℕ):ℕ:=slotsP d a U w+d*(2*(U*(U+2)+1)+3)+2
theorem encoded_grid_choose (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (seed:GridDraw Z b) (hb:∀i,0<b i):
    let S:GridSupports Z b:=fullGridSupport
    let s:Packed Z b:=⟨S,fullGridSeed seed⟩
    let final:=outerState L F alphabet s d
    let g:=gridChoose (fun k:GridSlot b=>List.ofFn (alphabet k.1).symm) (slotsOrder b) F S s.2 a L.B L.RT
    let ranks:=fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(alphabet i (g i j)).val)
    ∃ t≤gridClockP d a L.U L.w,
      Ticks (TM2.step (machine L.ha)) t
        (cfg (some (beginSlots d a)) none (stateWords L F alphabet s 0) b [] (fun _=>[]))
        (rawCfg none none (decodedFrame (stateWords L F alphabet final 0) b ranks d)):=by
  dsimp only
  let S:GridSupports Z b:=fullGridSupport
  let s:Packed Z b:=⟨S,fullGridSeed seed⟩
  let final:=outerState L F alphabet s d
  let g:=gridChoose (fun k:GridSlot b=>List.ofFn (alphabet k.1).symm) (slotsOrder b) F S s.2 a L.B L.RT
  let ranks:=fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(alphabet i (g i j)).val)
  have hS:∀k,final.1 k={g k.1 k.2}:=by
    intro k
    have hh:=outerState_single L F alphabet s k
    have hv:=outerState_values L F alphabet s k
    change final.1 k={((final.2 k).val)} at hh
    change (final.2 k).val=g k.1 k.2 at hv
    rw [hv] at hh
    exact hh
  have htrace (i:Fin d):∃ t≤2*(L.U*(L.U+2)+1)+3,Ticks (TM2.step GridFinalRanks.machine) t
      (GridFinalRanks.cfg (some .header) none (stateWords L F alphabet final 0 (GridCandidateMaster.support i)) [] [])
      (GridFinalRanks.cfg none none [] [] (ranks i)):=by
    obtain ⟨t,ht,hc⟩:=GridFinalRanks.encoded_final_ranks final.1 final.2 g hS alphabet i none
    have hf:=support_wire_bound final.1 alphabet final.2 i L.U L.hsize L.hslots
    exact ⟨t,by omega,hc⟩
  obtain ⟨n,hn,h₀⟩:=encoded_slots L F alphabet s (fun _=>rfl) hb
  obtain ⟨m,hm,h₁⟩:=decode_all L.ha (stateWords L F alphabet final 0) b ranks _ htrace
  exact ⟨n+m,by unfold gridClockP;omega,ticks_join h₀ h₁⟩
theorem result_exact {d a:ℕ} (s:GridCandidateMaster.Bank d a→List Bool) (count:Fin d→ℕ)
    (ranks:Fin d→List Bool) (i:Fin d):
    decodedFrame s count ranks d (.inr (.result i))=ranks i:=by rw [decoded_result,ite_eq_left i.isLt]
end SharpSparseBases.Algorithm.Binary.GridSlotsLoop
