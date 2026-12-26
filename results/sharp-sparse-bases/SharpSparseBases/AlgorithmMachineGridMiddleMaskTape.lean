module
public import SharpSparseBases.AlgorithmMachineGridMiddleMaskSource
public import SharpSparseBases.AlgorithmMachineGreedyBoxTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace GridMiddleMaskAxis
noncomputable section
deriving instance Fintype for Phase
end
theorem stack_calls (p:Phase):CountedStackCompiler.stackCalls (machine p)≤3:=by
  open StackLinker CountedStackCompiler in
  cases p with
  | copy p=>rw [machine,relocate_calls];exact FiniteFanout.calls slots slots_inj id p
  | mask p=>rw [machine,relocate_calls];exact (PrefixMask.stack_calls p).trans (by decide)
  | reverse p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | prepend p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | done=>decide +revert
end GridMiddleMaskAxis
namespace GridMiddleMaskLoop
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
noncomputable section
deriving instance Fintype for Phase
end
instance (d:ℕ):Inhabited (Phase d):=⟨.done⟩
theorem stack_calls {d:ℕ} (p:Phase d):stackCalls (machine p)≤3:=by
  cases p with
  | axis i p=>rw [machine,relocate_calls];exact GridMiddleMaskAxis.stack_calls p
  | done=>simp [machine,stackCalls]
private theorem stmt_support {d:ℕ} (q:Stmt d):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (@machine d)) S:=by
  have h:TM2.Supports (@machine d) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def inputP (X L:ℕ):ℕ:=X*(X+2)+1+X+L
def clockP (d X L:ℕ):ℕ:=let T:=d*axisP X+1;T*(1+3*(2*(inputP X L+3*T)+3))
theorem input_bound {d:ℕ} (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))) (tail:List Bool) (X:ℕ)
    (hN:∀i,N i≤X) (hB:∀i,(xs i).length≤X):
    Bounded (cfg (some (phaseAt d d)) none (ranks N xs) (sizes N) tail).stk (inputP X tail.length):=by
  intro b
  cases b with
  | rank i=>
    let pre:=(xs i).map Fin.val
    have hp:∀ j∈pre,j≤X:=by intro j hj;obtain ⟨a,_,rfl⟩:=List.mem_map.mp hj;exact a.isLt.le.trans (hN i)
    have h:=PrefixSelect.prefixWire_bound pre X hp
    change (UnaryRecordLookup.wire pre).length≤pre.length*(X+2)+1 at h
    change (UnaryRecordLookup.wire pre).length≤_
    have he:pre.length≤X:=by simpa [pre] using hB i
    have hm:=Nat.mul_le_mul_right (X+2) he
    unfold inputP;omega
  | size i=>change (List.replicate (N i) false).length≤_;rw [List.length_replicate];unfold inputP;have:=hN i;omega
  | out=>change tail.length≤_;unfold inputP;omega
  | _=>exact Nat.zero_le _
open SharpSparseBases.Algorithm
theorem encoded_source_one_tape {d:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
    {b N:Fin d→ℕ} (rz:∀i,Z i≃Fin (N i)) (g:GridDraw Z b) (tail:List Bool)
    (X:ℕ) (hN:∀i,N i≤X) (hb:∀i,b i≤X):
    let a:=cfg (some (phaseAt d d)) none
        (fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(rz i (g i j)).val)) (sizes N) tail
    let z:=cfg none none
        (fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(rz i (g i j)).val)) (sizes N)
        (GreedyBox.middleMask (fun i=>List.ofFn (rz i).symm) (fun i=>Finset.univ.image (g i))++tail)
    ∃ u:TapeCfg Alphabet (Phase d) Register,∃ t≤clockP d X tail.length,
      TrCfg z u∧Ticks (TM1.step (tr machine)) t (packedTape (inputP X tail.length) a) u:=by
  intro a z
  obtain ⟨n,hn,h⟩:=encoded_source rz g tail X hN hb
  have hA:=input_bound N (rankLists rz g) tail X hN (by intro i;simpa [rankLists] using hb i)
  rw [show ranks N (rankLists rz g)=(fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(rz i (g i j)).val)) from funext (rank_wire rz g)] at hA
  obtain ⟨u,t,ht,hr,hs⟩:=translate_run machine h (packedTape_related _ _ hA) (inputP X tail.length) 3 hA stack_calls
  rw [Nat.mul_comm n 3] at ht
  refine ⟨u,t,ht.trans (by unfold clockP;dsimp only;gcongr),hr,hs⟩
end GridMiddleMaskLoop
end SharpSparseBases.Algorithm.Binary
