module
public import SharpSparseBases.AlgorithmMachineWeightedGroupStages
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroup
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
noncomputable section
variable {d a:ℕ}
theorem threshold_ready (s:GridChosenProvision.Bank d a→List Bool)
    (R C N r g:ℕ) (I M Y mid out:List Bool)
    (hR:s (.inl (GridChosenProvision.radial 0))=List.replicate R false)
    (hN:s (.inl (GridChosenProvision.radial (Fin.last (d+1))))=List.replicate N false)
    (hI:s (GridChosenProvision.iOwner d a)=I)
    (hM:s (GridChosenProvision.mOwner d a)=M)
    (hY:s (GridChosenProvision.yOwner d a)=Y):
    project (thresholdLayout d a) (midState (owners s (threshRaw C r g out)) mid)=
      (WeightedThresholdMaster.input R C N r g I M Y mid out).stk:=by
  funext j
  change (midState (owners s (threshRaw C r g out)) mid (thresholdSlot j)).map id=_
  rw [List.map_id]
  cases j with
  | cycle j=>cases j with
    | inl j=>cases j with
      | source i=>
        fin_cases i <;> first
          | exact hR
          | exact hN
          | exact hI
          | exact hM
          | exact hY
          | rfl
      | child j=>rfl
      | work=>rfl
    | inr j=>rfl
  | triples j=>rfl
  | reverseTemp j=>rfl
  | out=>rfl

theorem guard_word (s:GridChosenProvision.Bank d a→List Bool) (ts:WeightedThresholdMaster.Bank→List Bool)
    (mid:List Bool) (I:List Bool) (hI:s (GridChosenProvision.iOwner d a)=I):
    midState (owners s ts) mid tableI=I:=hI

theorem guard_scratch (s:GridChosenProvision.Bank d a→List Bool) (ts:WeightedThresholdMaster.Bank→List Bool)
    (mid:List Bool):midState (owners s ts) mid .guardSaved=[]:=rfl

theorem queue_unchanged (s:GridChosenProvision.Bank d a→List Bool) (C r g:ℕ) (mid out:List Bool):
    midState (owners s (threshRaw C r g out)) mid (.threshold .out)=out:=rfl

end
end SharpSparseBases.Algorithm.Binary.WeightedGroup
