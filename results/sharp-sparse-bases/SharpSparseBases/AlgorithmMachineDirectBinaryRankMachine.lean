module
public import SharpSparseBases.AlgorithmMachineDirectFieldNat
public import SharpSparseBases.AlgorithmMachineUnaryFalseMove
public import SharpSparseBases.AlgorithmMachineTwoTableSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectBinaryRank
open Turing StackLinker CountedStackCompiler ConditionalTM2
inductive Bank | nat (k:DirectFieldNat.Bank) | header (i:Fin 3) | rowRev | tableRev | out
 deriving DecidableEq,Repr,Fintype
inductive Phase | head (i:Fin 3) (p:DirectFieldNat.Phase) | move (i:Fin 3) (p:UnaryFalseMove.Phase)
 | row | rank | rankNat (p:DirectFieldNat.Phase) | emit | rowEmit | drain | done | error
 deriving DecidableEq,Repr,Fintype
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Store:=Bank→List Bool
def raw:Bank:=.nat (.field .stream)
def count:Bank:=.nat (.unary .count)
def go (p:Phase):Stmt:=.goto fun _=>p
def natLayout:Layout DirectFieldNat.Alphabet Alphabet:=⟨⟨Bank.nat,fun _ _ h=>Bank.nat.inj h⟩,fun _=>Equiv.refl Bool⟩
def moveSlot (i:Fin 3):UnaryFalseMove.Bank→Bank
 | .source=>count | .out=>.header i
def moveLayout (i:Fin 3):Layout UnaryFalseMove.Alphabet Alphabet:=⟨⟨moveSlot i,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def nextHead (i:Fin 3):Phase:=if h:i.val+1<3 then .head ⟨i.val+1,h⟩ (.field (.length true)) else .row
def machine:Phase→Stmt
 | .head i p=>relocate natLayout (Phase.head i) (fun _=>.move i .next) (DirectFieldNat.machine p)
 | .move i p=>relocate (moveLayout i) (Phase.move i) (fun _=>nextHead i) (UnaryFalseMove.machine p)
 | .row=>.pop raw (fun _ b=>b) (.branch (·=some true)
      (.push .tableRev (fun _=>true) (go .rank)) (.branch (·=some false) (.push .tableRev (fun _=>false) (go .drain)) (go .error)))
 | .rank=>.pop raw (fun _ b=>b) (.branch (·=some true)
      (.push .rowRev (fun _=>true) (.load (fun _=>none) (go (.rankNat (.field (.length true)))))) 
      (.branch (·=some false) (.push .rowRev (fun _=>false) (go .rowEmit)) (go .error)))
 | .rankNat p=>relocate natLayout Phase.rankNat (fun _=>.emit) (DirectFieldNat.machine p)
 | .emit=>.pop count (fun _ b=>b) (.branch Option.isSome (.push .rowRev (fun _=>false) (go .emit)) (.push .rowRev (fun _=>true) (go .rank)))
 | .rowEmit=>.pop .rowRev (fun _ b=>b) (.branch Option.isSome
      (.push .tableRev (fun _=>true) (.push .tableRev (fun v=>v.getD false) (go .rowEmit)))
      (.push .tableRev (fun _=>false) (.push .tableRev (fun _=>false) (go .row))))
 | .drain=>.pop .tableRev (fun _ b=>b) (.branch Option.isSome (.push .out (fun b=>b.getD false) (go .drain)) (go .done))
 | .done | .error=>.load (fun _=>none) .halt
def owners (raw count:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool):Store
 | .nat (.field .stream)=>raw | .nat (.unary .count)=>count | .header i=>hs i
 | .rowRev=>rr | .tableRev=>tr | .out=>out | _=>[]
def cfg (q:Option Phase) (v:Register) (raw count:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool):Cfg:=
 ⟨q,v,owners raw count hs rr tr out⟩
def clean (q:Option Phase) (v:Register) (raw:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool):Cfg:=cfg q v raw [] hs rr tr out
def input (raw:List Bool):Cfg:=clean (some (.head 0 (.field (.length true)))) none raw (fun _=>[]) [] [] []
def heads (N r x:ℕ):Fin 3→List Bool:=fun i=>List.replicate (![N,r,x] i) false
def output (tab:List Bool) (N r x:ℕ):Cfg:=clean none none [] (heads N r x) [] [] tab
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
 cases p with
 | head i p=>rw [machine,relocate_calls];exact DirectFieldNat.stack_calls p
 | rankNat p=>rw [machine,relocate_calls];exact DirectFieldNat.stack_calls p
 | move i p=>rw [machine,relocate_calls];exact (UnaryFalseMove.stack_calls p).trans (by decide)
 | _=>decide
end SharpSparseBases.Algorithm.Binary.DirectBinaryRank
