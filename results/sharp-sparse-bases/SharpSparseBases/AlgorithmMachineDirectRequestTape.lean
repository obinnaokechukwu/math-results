module
public import SharpSparseBases.AlgorithmMachineDirectRequestSource
public import SharpSparseBases.AlgorithmMachineSingletonTape
public import SharpSparseBases.AlgorithmMachineTwoAllTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectRequestLoop
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm PivotAttemptCycle
namespace DirectFinite
noncomputable section
deriving instance Fintype for DirectTableCell.Phase
deriving instance Fintype for DirectRequestLoop.Phase
end
end DirectFinite
instance : Inhabited Phase:=⟨.nextTarget⟩
theorem finite_support:∃S,TM1.Supports (tr DirectRequestLoop.machine) S:=SingletonTape.finite_support _
def inputSize (R r L:ℕ):ℕ:=R+r+L+1
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem input_bound (tab:List Bool) (R r:ℕ):Bounded (input tab R r).stk (inputSize R r tab.length):=by
 intro j
 cases j with
 | row j=>cases j with
   | index=>simp [input,cfg,DirectTableCell.owners,inputSize]
   | packet k=>cases k <;> simp [input,cfg,DirectTableCell.owners,inputSize] <;> omega
 | lookup j=>cases j <;> simp [input,cfg,DirectTableCell.owners,inputSize] <;> omega
 | cell j=>cases j with
   | field k=>cases k <;> simp [input,cfg,DirectTableCell.owners,inputSize] <;> omega
   | saved=>simp [input,cfg,DirectTableCell.owners,inputSize]
   | out=>simp [input,cfg,DirectTableCell.owners,inputSize]
 | saved=>simp [input,cfg,DirectTableCell.owners,inputSize]
 | reversed=>simp [input,cfg,DirectTableCell.owners,inputSize]

theorem encoded_source_one_tape {R r N:ℕ} (T:TwoTable R r N):
 let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
 let out:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder twoOrder) (directIncidence T))
 ∃z:TapeCfg Alphabet Phase Register,∃n≤SingletonTape.ordinaryClock (inputSize R r tab.length) (clock R r N tab.length) 4,
 TrCfg (output tab R out) z ∧
 Ticks (TM1.step (tr DirectRequestLoop.machine)) n (packedTape (inputSize R r tab.length) (input tab R r)) z:=by
 intro tab out
 obtain ⟨k,hk,h⟩:=encoded_source T
 exact SingletonTape.translated DirectRequestLoop.machine _ _ _ k _ 4 (input_bound tab R r) hk stack_calls h
end SharpSparseBases.Algorithm.Binary.DirectRequestLoop
