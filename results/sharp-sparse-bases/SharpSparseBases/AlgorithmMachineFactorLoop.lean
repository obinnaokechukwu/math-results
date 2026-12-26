module
public import SharpSparseBases.AlgorithmMachineFactorBridge
public import SharpSparseBases.AlgorithmMachineRowTape

/-! # Actual successive prepared factor rows
Every factor is physically read in order. Each complete new coefficient
row is executed from the old row and then moved to become the next
previous row. No free row replacement or input-stream reconstruction.
The externally prepared degree-address stream is still an explicit input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FactorLoop
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open StackLinker CountedStackCompiler
abbrev Bank := RowBridge.Bank
abbrev Alphabet := RowBridge.Alphabet
abbrev Register := Option Bool
inductive Phase | bridge (p : FactorBridge.Phase) | reset | compute (p : RowLoop.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def bridgeLayout : Layout FactorBridge.Alphabet Alphabet :=
  ⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
def rowLayout : Layout RowLoop.Alphabet Alphabet :=
  ⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
def bridgeFinish (r : Register) : Phase :=
  match r with | some true=>.reset | some false=>.done | none=>.bridge .scan
def machine : Phase→Stmt
  | .bridge p=>relocate bridgeLayout Phase.bridge bridgeFinish (FactorBridge.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.compute (.bridge .scan))
  | .compute p=>relocate rowLayout Phase.compute (fun _=>.bridge .clear) (RowLoop.machine p)
  | .done=>.halt

abbrev Entries := List (List CoeffLoop.TermSpec)
def encodedFactorStream (w : ℕ) : List Entries→List Bool
  | []=>[false]
  | e::es=>true::(RowLoop.encodedRowStream w e++encodedFactorStream w es)

def input (w : ℕ) (row : List Bool) (es : List Entries) : Cfg :=
  ⟨some (.bridge .scan),none,
    RowBridge.owners row [] (encodedFactorStream w es) (RowLoop.zeroWord w) [] [] []⟩

def output (w : ℕ) (row : List Bool) : Cfg :=
  ⟨none,some false,RowBridge.owners row [] [] (RowLoop.zeroWord w) [] [] []⟩

def Valid (w : ℕ) : List Bool→List Entries→Prop
  | _,[]=>True
  | row,e::es=>
    (∀ qs∈e,∀ q∈qs,q.Valid w row)∧
    (∀ qs∈e,CoeffLoop.termSum qs<2^w)∧Valid w (RowLoop.resultRow w e) es

def lastRow (w : ℕ) : List Bool→List Entries→List Bool
  | row,[]=>row
  | _,e::es=>lastRow w (RowLoop.resultRow w e) es

def price (w : ℕ) : List Bool→List Entries→ℕ
  | _,[]=>3
  | row,e::es=>RowLoop.price w row.length e+row.length+2*(RowLoop.resultRow w e).length+8+
      price w (RowLoop.resultRow w e) es

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | bridge p=>rw [machine,relocate_calls]; exact (FactorBridge.stack_calls p).trans (by decide)
  | reset=>decide
  | compute p=>rw [machine,relocate_calls]; exact RowLoop.stack_calls p
  | done=>decide

private theorem bridge_project (s : ∀ k,List (Alphabet k)) : project bridgeLayout s=s := by
  funext k
  change (s k).map id=_
  simp
private theorem row_project (s : ∀ k,List (Alphabet k)) : project rowLayout s=s := by
  funext k
  change (s k).map id=_
  simp

theorem one_factor (w : ℕ) (row : List Bool) (e : Entries) (es : List Entries)
    (hq : ∀ qs∈e,∀ q∈qs,q.Valid w row) (hf : ∀ qs∈e,CoeffLoop.termSum qs<2^w) :
    ∃ n≤RowLoop.price w row.length e+row.length+2*(RowLoop.resultRow w e).length+8,
      Ticks (TM2.step machine) n (input w row (e::es))
        (input w (RowLoop.resultRow w e) es) := by
  let stream:=RowLoop.encodedRowStream w e++encodedFactorStream w es
  have hscan:=FactorBridge.scan_continue row stream (RowLoop.zeroWord w) none
  have hr : Related bridgeLayout Phase.bridge bridgeFinish
      (FactorBridge.cfg (some .scan) none row (true::stream) (RowLoop.zeroWord w) [] [])
      (input w row (e::es)) := by
    refine ⟨rfl,rfl,?_⟩
    rw [bridge_project]
    rfl
  obtain ⟨s,hs,hv,_⟩:=halt_to_next bridgeLayout Phase.bridge bridgeFinish
    FactorBridge.machine machine (fun _=>rfl) hscan hr
  rw [bridge_project] at hv
  rw [hv] at hs
  let o:=RowBridge.owners row [] stream (RowLoop.zeroWord w) [] [] []
  have hreset : TM2.step machine ⟨some .reset,some true,o⟩=
      some ⟨some (.compute (.bridge .scan)),none,o⟩ := rfl
  obtain ⟨n,hn,ht⟩:=RowLoop.full_row_tail w row [] e (encodedFactorStream w es) hq hf
  have hrel : Related rowLayout Phase.compute (fun _=>.bridge .clear)
      (RowLoop.inputTail w row [] e (encodedFactorStream w es))
      ⟨some (.compute (.bridge .scan)),none,o⟩ := by
    refine ⟨rfl,rfl,?_⟩
    rw [row_project]
    rfl
  obtain ⟨u,hu,hview,_⟩:=halt_to_next rowLayout Phase.compute (fun _=>.bridge .clear)
    RowLoop.machine machine (fun _=>rfl) ht hrel
  rw [row_project] at hview
  rw [hview] at hu
  have hswap:=FactorBridge.swap_rows row (RowLoop.resultRow w e) (encodedFactorStream w es)
    (RowLoop.zeroWord w) (some false)
  have hrel' : Related bridgeLayout Phase.bridge bridgeFinish
      (FactorBridge.cfg (some .clear) (some false) row (encodedFactorStream w es)
        (RowLoop.zeroWord w) [] (RowLoop.resultRow w e))
      ⟨some (.bridge .clear),some false,u⟩ := by
    refine ⟨rfl,rfl,?_⟩
    rw [bridge_project,hview]
    rfl
  obtain ⟨v,hv',hview',_⟩:=halt_to_next bridgeLayout Phase.bridge bridgeFinish
    FactorBridge.machine machine (fun _=>rfl) hswap hrel'
  rw [bridge_project] at hview'
  rw [hview',hview] at hv'
  have hfull:=ticks_join (ticks_join (ticks_join hs (ticks_one hreset)) hu) hv'
  refine ⟨2+1+n+(row.length+2*(RowLoop.resultRow w e).length+4),?_,?_⟩
  · simp at hn
    omega
  · simpa only [bridgeFinish,RowLoop.outputTail,List.nil_append,FactorBridge.cfg,input] using hfull

theorem finish (w : ℕ) (row : List Bool) :
    Ticks (TM2.step machine) 3 (input w row []) (output w row) := by
  have h:=FactorBridge.scan_finish row [] (RowLoop.zeroWord w) none
  have hr : Related bridgeLayout Phase.bridge bridgeFinish
      (FactorBridge.cfg (some .scan) none row [false] (RowLoop.zeroWord w) [] [])
      (input w row []) := by
    refine ⟨rfl,rfl,?_⟩
    rw [bridge_project]
    rfl
  obtain ⟨s,hs,hv,_⟩:=halt_to_next bridgeLayout Phase.bridge bridgeFinish
    FactorBridge.machine machine (fun _=>rfl) h hr
  rw [bridge_project] at hv
  rw [hv] at hs
  have hh : TM2.step machine ⟨some .done,some false,(output w row).stk⟩=
      some (output w row) := rfl
  exact ticks_join hs (ticks_one hh)

theorem full_factors (w : ℕ) (row : List Bool) (es : List Entries) (h : Valid w row es) :
    ∃ n≤price w row es,
      Ticks (TM2.step machine) n (input w row es) (output w (lastRow w row es)) := by
  induction es generalizing row with
  | nil=>exact ⟨3,le_rfl,finish w row⟩
  | cons e es ih=>
    obtain ⟨hq,hf,hr⟩:=h
    obtain ⟨n,hn,ht⟩:=one_factor w row e es hq hf
    obtain ⟨m,hm,hs⟩:=ih (RowLoop.resultRow w e) hr
    exact ⟨n+m,Nat.add_le_add hn hm,ticks_join ht hs⟩

end SharpSparseBases.Algorithm.Binary.FactorLoop
