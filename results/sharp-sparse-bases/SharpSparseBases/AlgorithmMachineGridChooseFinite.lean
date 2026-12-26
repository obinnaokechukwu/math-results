module
public import SharpSparseBases.AlgorithmMachineGridPrepChoose
public import SharpSparseBases.AlgorithmMachineGridSourceMasterTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace GridChooseFiniteInstances
deriving instance Fintype for AddPair.Phase
deriving instance Fintype for CrossSumCompare.Phase
deriving instance Fintype for CrossSumPreserve.Phase
deriving instance Fintype for CrossSumChoose.Phase
deriving instance Fintype for GridSelectRank.Phase
deriving instance Fintype for GridBestCopy.Phase
deriving instance Fintype for GridLedgerReset.Phase
deriving instance Fintype for GridCandidateMaster.Phase
deriving instance Fintype for GridRankLoop.Phase
deriving instance Fintype for GridSlotsLoop.Phase
deriving instance Fintype for GridInitCommand.Phase
deriving instance Fintype for GridInitPlan.Phase
deriving instance Fintype for GridPrep.Phase
instance {d a:ℕ}:Inhabited (GridPrep.Phase d a):=⟨.done⟩
end GridChooseFiniteInstances
open Turing CountedStackCompiler StackLinker
namespace GridSelectedCode
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy q=>rw [machine,relocate_calls];exact CompactCopy.stack_calls q
  | restore b=>cases b <;> decide
  | _=>decide
end GridSelectedCode
namespace GridSupportReplace
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by cases p <;> decide
end GridSupportReplace
namespace GridSelectedSupportWrite
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | code q=>rw [machine,relocate_calls];exact GridSelectedCode.stack_calls q
  | replace q=>rw [machine,relocate_calls];exact GridSupportReplace.stack_calls q
  | done=>decide
end GridSelectedSupportWrite
namespace GridSelectRank
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | compare q=>rw [machine,relocate_calls];exact CrossSumChoose.stack_calls q
  | copy q=>rw [machine,relocate_calls];exact CompactCopy.stack_calls q
  | dispatch b=>cases b <;> decide
  | done b=>cases b <;> decide
  | retire=>decide
end GridSelectRank
namespace GridBestCopy
theorem stack_calls (all:Bool) (p:Phase):stackCalls (machine all p)≤3:=by
  cases p with
  | copy f q=>rw [machine,relocate_calls];exact CompactCopy.stack_calls q
  | done=>cases all <;> decide
end GridBestCopy
namespace GridLedgerReset
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | clear q=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ q).trans (by decide)
  | copy c q=>rw [machine,relocate_calls];exact CompactCopy.stack_calls q
  | done=>decide
end GridLedgerReset
namespace GridCandidateMaster
theorem stack_calls {d a:ℕ} (axis:Fin d) (ha:0<a) (p:Phase d a):stackCalls (machine axis ha p)≤4:=by
  cases p with
  | fix first q=>rw [machine,relocate_calls];exact (GridSelectedSupportWrite.stack_calls q).trans (by decide)
  | score first q=>cases q with
    | done b=>simp [machine,stackCalls]
    | run i p q=>simp only [machine,relocate_calls];exact GridSourceMaster.stack_calls d a ha _
  | choose b q=>rw [machine,relocate_calls];exact (GridSelectRank.stack_calls q).trans (by decide)
  | afterChoose b keep=>simp [machine,stackCalls]
  | copy b first q=>rw [machine,relocate_calls];exact (GridBestCopy.stack_calls first q).trans (by decide)
  | restore q=>rw [machine,relocate_calls];exact (GridSupportReplace.stack_calls q).trans (by decide)
  | reset q=>rw [machine,relocate_calls];exact (GridLedgerReset.stack_calls q).trans (by decide)
  | done=>simp [machine,stackCalls]
end GridCandidateMaster
namespace GridRankLoop
theorem stack_calls {d a:ℕ} (axis:Fin d) (ha:0<a) (p:Phase d a):stackCalls (machine axis ha p)≤4:=by
  cases p with
  | prepare q=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls q).trans (by decide)
  | first=>simp [machine,stackCalls]
  | candidate q=>rw [machine,relocate_calls];exact GridCandidateMaster.stack_calls axis ha q
  | advance=>simp [machine,stackCalls]
  | commit q=>rw [machine,relocate_calls];exact (GridSelectedSupportWrite.stack_calls q).trans (by decide)
  | clean q=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ q).trans (by decide)
  | done=>simp [machine,stackCalls]
end GridRankLoop
namespace GridFinalRanks
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | reverse q=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls q).trans (by decide)
  | _=>decide
end GridFinalRanks
namespace GridSlotsLoop
theorem stack_calls {d a:ℕ} (ha:0<a) (p:Phase d a):stackCalls (machine ha p)≤4:=by
  cases p with
  | prepare i q=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls q).trans (by decide)
  | slot i q=>rw [machine,relocate_calls];exact GridRankLoop.stack_calls i ha q
  | decode i q=>rw [machine,relocate_calls];exact GridFinalRanks.stack_calls q
  | _=>simp [machine,stackCalls]
end GridSlotsLoop
namespace GridSupportFullInit
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by cases p <;> decide
end GridSupportFullInit
namespace GridInitCommand
theorem stack_calls {H:Type} (c:Command H) (p:Phase):stackCalls (machine c p)≤4:=by
  cases p with
  | copy q=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls q).trans (by decide)
  | full q=>rw [machine,relocate_calls];exact GridSupportFullInit.stack_calls q
  | _=>simp [machine,stackCalls]
end GridInitCommand
namespace GridInitPlan
theorem stack_calls {n:ℕ} {H:Type} (cs:Fin n→GridInitCommand.Command H) (p:Phase n):stackCalls (machine cs p)≤4:=by
  cases p with
  | run i q=>rw [machine,relocate_calls];exact GridInitCommand.stack_calls (cs i) q
  | done=>simp [machine,stackCalls]
end GridInitPlan
namespace GridPrep
theorem stack_calls {d a:ℕ} (ha:0<a) (p:Phase d a):stackCalls (machine d a ha p)≤4:=by
  cases p with
  | prep q=>rw [machine,relocate_calls];exact GridInitPlan.stack_calls (commands d a) q
  | choose q=>rw [machine,relocate_calls];exact GridSlotsLoop.stack_calls ha q
  | done=>simp [machine,stackCalls]
end GridPrep
end
end SharpSparseBases.Algorithm.Binary
