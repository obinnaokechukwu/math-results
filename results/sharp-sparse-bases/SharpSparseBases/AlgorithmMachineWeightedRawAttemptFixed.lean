module
public import SharpSparseBases.AlgorithmMachineWeightedRawAttemptSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedRawAttempt
theorem positive_j (g k:ℕ) (hg:0<g) (hk:0<k):
    DescriptorInitialPair.jMachine g k=DescriptorInitialPair.jMachine 1 1:=by
  have h:0<g*k:=Nat.mul_pos hg hk
  simp [DescriptorInitialPair.jMachine,h]
theorem positive_initial (g k:ℕ) (hg:0<g) (hk:0<k):
    DescriptorInitialPreparedRun.machine g k=DescriptorInitialPreparedRun.machine 1 1:=by
  funext p
  cases p with
  | pair p=>simp only [DescriptorInitialPreparedRun.machine,positive_j g k hg hk]
  | _=>rfl
theorem positive_prefix (g k:ℕ) (hg:0<g) (hk:0<k):
    WeightedTrialPrefix.machine g k=WeightedTrialPrefix.machine 1 1:=by
  funext p
  cases p with
  | initial p=>simp only [WeightedTrialPrefix.machine,positive_initial g k hg hk]
  | _=>rfl
theorem positive_mask (g k:ℕ) (hg:0<g) (hk:0<k):
    WeightedTrialMask.machine g k=WeightedTrialMask.machine 1 1:=by
  funext p
  cases p with
  | trial p=>simp only [WeightedTrialMask.machine,positive_prefix g k hg hk]
  | branch ok=>cases ok <;> rfl
  | _=>rfl
theorem positive_queue (g k:ℕ) (hg:0<g) (hk:0<k):
    WeightedTrialQueue.machine g k=WeightedTrialQueue.machine 1 1:=by
  funext p
  cases p with
  | trial p=>simp only [WeightedTrialQueue.machine,positive_mask g k hg hk]
  | branch ok=>cases ok <;> rfl
  | _=>rfl
theorem positive_machine (g k:ℕ) (hg:0<g) (hk:0<k):
    machine g k=machine 1 1:=by
  funext p
  cases p with
  | queue p=>simp only [machine,positive_queue g k hg hk]
  | _=>rfl
end SharpSparseBases.Algorithm.Binary.WeightedRawAttempt
