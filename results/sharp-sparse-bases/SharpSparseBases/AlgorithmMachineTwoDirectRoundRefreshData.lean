module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundHostTape
public import SharpSparseBases.AlgorithmMachineStaticFrameRefresh
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open TwoDirectRoundHost TwoSampleRowSource TwoDirectFeedback
open SharpSparseBases.Algorithm
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
local instance fEq:DecidableEq F:=TwoDirectRoundHost.fEq
local instance cEq:DecidableEq C:=TwoDirectRoundHost.cEq
local instance lEq:DecidableEq L:=TwoDirectRoundHost.lEq
local instance bankEq:DecidableEq Bank:=TwoDirectRoundHost.bankEq
def keep:Bank→Bool
 | .inl j=>decide (j≠queueKey)
 | .inr (.inl (.inl .originalM))=>true
 | .inr (.inl (.inl .dim))=>true
 | .inr (.inr j)=>decide (j=TwoCompletionLedger.best ∨ j=TwoCompletionLedger.valid)
 | _=>false
theorem keep_queue:keep (.inl queueKey)=false:=by simp [keep]
theorem hD:0<StaticFrameRefresh.D keep:=Fintype.card_pos_iff.mpr ⟨⟨.inl queueKey,keep_queue⟩⟩
variable {N r:ℕ}
def template (T:TwoTable N r N) (x:Fin N) (w:ℕ):Bank→List Bool:=
  (TwoDirectRoundHost.input false T ∅ x w emptyGridBox emptyGridBox false).stk

theorem gen_alias_independent (side:Bool) (j:C):
    (genRoute side j).isSome=(genRoute false j).isSome:=by
  cases j with
  | inl j=>cases j with | matrix j=>cases j <;> rfl | _=>rfl
  | inr j=>cases j with
    | inr j=>cases j with | rev j=>cases j <;> rfl | _=>rfl
    | _=>rfl
end
end SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
