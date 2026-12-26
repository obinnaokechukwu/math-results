module
public import SharpSparseBases.AlgorithmMachinePenaltyTupleSource
public import SharpSparseBases.AlgorithmMachineDescriptorTupleLoop
import Mathlib.Tactic

/-! Actual dynamic-penalty repeated stream. Its sign is computed afresh
inside each complete physical source tuple cycle, not assumed constant
or supplied by the input. Each next record is reached from the actual
prior terminal state. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PenaltyTupleLoop
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev Bank:=PenaltyTupleCore.Bank
abbrev Alphabet:=PenaltyTupleCore.Alphabet
abbrev Register:=Option Bool
inductive Phase | check | cycle (p:PenaltyTupleCore.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def streamBank:Bank:=.base none
def start:PenaltyTupleCore.Phase:=.parse (.read (UnaryTupleRead.start 5))
def layout:Layout Alphabet Alphabet:=⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
noncomputable def machine (nz jp jnz:Bool):Phase→Stmt
  | .check=>.pop streamBank (fun _ x=>x) (.branch (fun r=>r==some true)
      (.push streamBank (fun _=>true) (.load (fun _=>none) (.goto fun _=>.cycle start)))
      (.load (fun _=>none) (.goto fun _=>.done)))
  | .cycle p=>relocate layout Phase.cycle (fun _=>.check) (PenaltyTupleCore.machine nz jp jnz p)
  | .done=>.halt
def cfg (p:Option Phase) (s:DescriptorEmitJob.Bank→List Bool) (stream data:List Bool) (weights:DescriptorWeight.Owner→List Bool):Cfg:=
  ⟨p,none,PenaltyTupleCore.owners (DescriptorTupleLoad.owners s stream) data weights⟩
theorem check_step (nz jp jnz:Bool) (s:DescriptorEmitJob.Bank→List Bool) (tail data:List Bool) (weights:DescriptorWeight.Owner→List Bool):
    TM2.step (machine nz jp jnz) (cfg (some .check) s (true::tail) data weights)=
      some (cfg (some (.cycle start)) s (true::tail) data weights):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,streamBank,PenaltyTupleCore.owners,DescriptorTupleLoad.owners,Function.update]
theorem one_cycle (nz jp jnz:Bool) (x:Fin 5→ℕ) (s z:DescriptorEmitJob.Bank→List Bool) (tail data:List Bool)
    (weights:DescriptorWeight.Owner→List Bool) (n:ℕ)
    (h:Ticks (TM2.step (PenaltyTupleCore.machine nz jp jnz)) n
      (PenaltyTupleCore.cfg (some start) none (DescriptorTupleLoad.owners s (UnaryTupleRead.wire x++tail)) data weights)
      (PenaltyTupleCore.cfg none none (DescriptorTupleLoad.owners z tail) data weights)):
    Ticks (TM2.step (machine nz jp jnz)) (n+1)
      (cfg (some .check) s (UnaryTupleRead.wire x++tail) data weights) (cfg (some .check) z tail data weights):=by
  obtain ⟨ts,hs⟩:=DescriptorTupleLoop.wire_head (by decide:0<5) x
  have hc:TM2.step (machine nz jp jnz) (cfg (some .check) s (UnaryTupleRead.wire x++tail) data weights)=
    some (cfg (some (.cycle start)) s (UnaryTupleRead.wire x++tail) data weights):=by rw [hs];exact check_step nz jp jnz s (ts++tail) data weights
  have hr:Related layout Phase.cycle (fun _=>.check)
      (PenaltyTupleCore.cfg (some start) none (DescriptorTupleLoad.owners s (UnaryTupleRead.wire x++tail)) data weights)
      (cfg (some (.cycle start)) s (UnaryTupleRead.wire x++tail) data weights):=by
    refine ⟨rfl,rfl,?_⟩;funext q;change (PenaltyTupleCore.owners _ _ _ q).map id=_;simp [PenaltyTupleCore.cfg]
  obtain ⟨t,ht,hp,_⟩:=halt_to_next layout Phase.cycle (fun _=>.check)
    (PenaltyTupleCore.machine nz jp jnz) (machine nz jp jnz) (fun _=>rfl) h hr
  have he:t=PenaltyTupleCore.owners (DescriptorTupleLoad.owners z tail) data weights:=by
    funext q;have h:=congrFun hp q;change (t q).map id=_ at h;simpa [PenaltyTupleCore.cfg] using h
  rw [he] at ht
  simpa [cfg,Nat.add_comm] using ticks_join (ticks_one hc) ht
theorem finish (nz jp jnz:Bool) (s:DescriptorEmitJob.Bank→List Bool) (tail data:List Bool) (weights:DescriptorWeight.Owner→List Bool):
    Ticks (TM2.step (machine nz jp jnz)) 2 (cfg (some .check) s (false::tail) data weights) (cfg none s tail data weights):=by
  have h:TM2.step (machine nz jp jnz) (cfg (some .check) s (false::tail) data weights)=some (cfg (some .done) s tail data weights):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,streamBank,PenaltyTupleCore.owners,DescriptorTupleLoad.owners,Function.update]
    funext q;cases q with
    | base b=>cases b <;> rfl
    | _=>rfl
  have h':TM2.step (machine nz jp jnz) (cfg (some .done) s tail data weights)=some (cfg none s tail data weights):=rfl
  exact ticks_join (ticks_one h) (ticks_one h')
end SharpSparseBases.Algorithm.Binary.PenaltyTupleLoop
