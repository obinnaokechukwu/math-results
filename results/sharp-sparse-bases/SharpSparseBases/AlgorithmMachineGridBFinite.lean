module
public import SharpSparseBases.AlgorithmMachineGridBComplete
public import SharpSparseBases.AlgorithmMachineAuxiliaryPhysicalVerified
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace GridBFiniteInstances
deriving instance Fintype for GridRootMachine.Phase
deriving instance Fintype for GridBMachine.Phase
instance : Inhabited GridBMachine.Phase:=⟨.done⟩
end GridBFiniteInstances
open Turing CountedStackCompiler StackLinker
namespace GridRootMachine
theorem pushCount_calls (k:ℕ) (s:Stmt):stackCalls (pushCount k s)=k+stackCalls s:=by induction k <;> simp [pushCount,stackCalls, *] ;omega
theorem stack_calls (k:ℕ) (p:Phase):stackCalls (machine k p)≤k+4:=by
  cases p with
  | copy p q=>rw [machine,relocate_calls];exact (GridInitCommand.stack_calls (copyCmd p) q).trans (by omega)
  | tokens=>rw [machine,pushCount_calls];simp [stackCalls]
  | power q=>rw [machine,relocate_calls];exact (FixedPower.stack_calls q).trans (by omega)
  | compare q=>rw [machine,relocate_calls];exact (WordCompare.stack_calls q).trans (by omega)
  | increment q=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls q).trans (by omega)
  | retire ok=>cases ok <;> simp [machine,stackCalls]
  | done=>simp [machine,stackCalls]
end GridRootMachine
namespace GridBMachine
theorem pushCount_calls (a:ℕ) (s:Stmt):stackCalls (pushCount a s)=a+stackCalls s:=by induction a <;> simp [pushCount,stackCalls, *] ;omega
def calls (k a:ℕ):ℕ:=k+a+4
theorem stack_calls (k a:ℕ) (p:Phase):stackCalls (machine k a p)≤calls k a:=by
  unfold calls
  cases p with
  | root q=>rw [machine,relocate_calls];exact (GridRootMachine.stack_calls k q).trans (by omega)
  | shift=>simp [machine,stackCalls]
  | reverse q=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls q).trans (by omega)
  | decode q=>rw [machine,relocate_calls];exact (BinaryUnaryCount.stack_calls q).trans (by omega)
  | copy c q=>rw [machine,relocate_calls];exact (GridInitCommand.stack_calls (cmd c) q).trans (by omega)
  | divide q=>rw [machine,relocate_calls];exact (UnaryFloorDiv.stack_calls q).trans (by omega)
  | convert q=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls q).trans (by omega)
  | tokens=>rw [machine,pushCount_calls];simp [stackCalls] ;omega
  | power q=>rw [machine,relocate_calls];exact (FixedPower.stack_calls q).trans (by omega)
  | done=>simp [machine,stackCalls]
end GridBMachine
end
end SharpSparseBases.Algorithm.Binary
