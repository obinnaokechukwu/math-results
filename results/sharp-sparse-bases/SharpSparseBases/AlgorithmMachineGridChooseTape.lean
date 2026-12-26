module
public import SharpSparseBases.AlgorithmMachineGridChooseFinite
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPrep
noncomputable section
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker GridCandidateMaster GridDynamicOwners GridJobs GridOnline GridSupportLookup GridSlotsLoop GridSourceMaster
open CountedTapeShuttle (TapeCfg)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
private theorem stmt_support {d a:ℕ} (p:TM2.Stmt (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool)):
    TM2.SupportsStmt Finset.univ p:=by
  induction p with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d a:ℕ) (ha:0<a):∃ S,TM1.Supports (tr (machine d a ha)) S:=by
  have h:TM2.Supports (machine d a ha) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+4*(2*(L+T*4)+3))
theorem ordinary_run {d a:ℕ} (ha:0<a) (x y:TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool)) (n L T:ℕ)
    (h:Ticks (TM2.step (machine d a ha)) n x y) (hn:n≤T) (hB:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet (Phase d a) (Option Bool),∃ t≤tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr (machine d a ha))) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run _ h (packedTape_related _ _ hB) _ 4 hB (stack_calls ha)
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  unfold tapeClock
  gcongr
def initialP (d U w:ℕ):ℕ:=U^(d+2)+U+w
theorem raw_initial_bound {d a:ℕ} (b sizes:Fin d→ℕ) (R N w B RT U:ℕ) (data:List Bool)
    (hR:R≤U) (hN:N≤U) (hb:∀i,b i≤U) (hs:∀i,sizes i≤U) (hd:data.length≤U^(d+2)):
    Bounded ((cfg (d:=d) (a:=a) (some (startPhase d a)) none (rawFrame b sizes R N w B RT data)).stk) (initialP d U w):=by
  intro k
  have hw:w≤ initialP d U w:=by unfold initialP;omega
  have hu:U≤ initialP d U w:=by unfold initialP;omega
  have hdata:data.length≤ initialP d U w:=by unfold initialP;omega
  cases k with
  | inr k=>exact Nat.zero_le _
  | inl k=>cases k with
    | inr k=>cases k with
      | count i=>change (RowLookup.tokens (b i)).length≤_;simpa [RowLookup.tokens] using (hb i).trans hu
      | _=>exact Nat.zero_le _
    | inl k=>cases k with
      | inr k=>cases k <;> exact Nat.zero_le _
      | inl k=>cases k with
        | inr k=>exact Nat.zero_le _
        | inl k=>cases k with
          | inr k=>exact Nat.zero_le _
          | inl k=>cases k with
            | radix i=>
              change (RowLookup.tokens (LocalGridLookup.rad d R N sizes i)).length≤_
              simpa [RowLookup.tokens] using (GridLocalPlan.rad_bound U hR hN hs i).trans hu
            | data=>exact hdata
            | B=>change (bits w B).length≤_;simpa only [bits_length] using hw
            | RT=>change (bits w RT).length≤_;simpa only [bits_length] using hw
            | zero=>change (bits w 0).length≤_;simpa only [bits_length] using hw
            | one=>change (bits w 1).length≤_;simpa only [bits_length] using hw
            | _=>exact Nat.zero_le _
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem encoded_grid_raw_one_tape (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (seed:GridDraw Z b) (hb:∀i,0<b i):
    let S:GridSupports Z b:=fullGridSupport
    let s:Packed Z b:=⟨S,fullGridSeed seed⟩
    let final:=outerState L F alphabet s d
    let g:=gridChoose (fun k:GridSlot b=>List.ofFn (alphabet k.1).symm) (slotsOrder b) F S s.2 a L.B L.RT
    let ranks:=fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(alphabet i (g i j)).val)
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let x:=cfg (some (startPhase d a)) none (rawFrame b sizes R N L.w L.B L.RT data)
    let y:=cfg none none (decodedFrame (stateWords L F alphabet final 0) b ranks d)
    ∃ z:TapeCfg Alphabet (Phase d a) (Option Bool),∃ t≤tapeClock (initialP d L.U L.w) (price d a L.U L.w),
      TrCfg y z ∧ Ticks (TM1.step (tr (machine d a L.ha))) t (packedTape (initialP d L.U L.w) x) z:=by
  dsimp only
  obtain ⟨t,ht,hc⟩:=encoded_grid_raw L F alphabet seed hb
  exact ordinary_run L.ha _ _ t (initialP d L.U L.w) (price d a L.U L.w) hc ht
    (raw_initial_bound b sizes R N L.w L.B L.RT L.U _ L.hR L.hN L.hslots L.hsize
      (GridJobIteration.source_data_bound F alphabet L.U L.hsize L.hR L.hN))
end
end SharpSparseBases.Algorithm.Binary.GridPrep
