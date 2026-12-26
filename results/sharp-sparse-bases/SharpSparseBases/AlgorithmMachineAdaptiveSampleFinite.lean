module
public import SharpSparseBases.AlgorithmMachineAdaptiveSamplePark
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptRearm
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace AdaptiveSampleFiniteInstances
noncomputable section
deriving instance Fintype for SampleRawParams.Phase
deriving instance Fintype for SampleOuterLoop.LiftGroupPhase
deriving instance Fintype for SampleOuterLoop.RearmPhase
deriving instance Fintype for SampleOuterLoop.Phase
deriving instance Fintype for SampleOuterLoop.MainPhase
end
end AdaptiveSampleFiniteInstances
namespace AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SampleOuterLoop
variable {d:ℕ} {X:Type}
def sampleCalls (d:ℕ):ℕ:=max 3 (SampleGroupAttempt.calls d)
theorem lifted_group_calls (d:ℕ) (p:LiftGroupPhase d):stackCalls (liftedGroup d p)≤sampleCalls d:=by
 cases p with
 | run p=>rw [liftedGroup,relocate_calls];exact (SampleGroupAttempt.stack_calls d p).trans (le_max_right ..)
 | done=>simp [liftedGroup,stackCalls]
theorem sample_rearm_calls (d:ℕ) (p:RearmPhase d (LiftGroupPhase d)):
    stackCalls (rearmMachine (liftedGroup d) p)≤sampleCalls d:=by
 cases p with
 | run p=>rw [rearmMachine,relocate_calls];exact lifted_group_calls d p
 | drain p=>rw [rearmMachine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by unfold sampleCalls;omega)
 | done=>simp [rearmMachine,stackCalls]
theorem sample_loop_calls (d:ℕ) (p:SampleOuterLoop.Phase d (RearmPhase d (LiftGroupPhase d))):
    stackCalls (SampleOuterLoop.machine (rearmMachine (liftedGroup d)) (.run (.run (SampleGroupAttempt.start d))) p)≤sampleCalls d:=by
 cases p with
 | params p=>rw [SampleOuterLoop.machine,relocate_calls];exact (SampleRawParams.stack_calls p).trans (le_max_left ..)
 | decode p=>rw [SampleOuterLoop.machine,relocate_calls];exact (SampleAttemptDecode.stack_calls p).trans (by unfold sampleCalls;omega)
 | group p=>rw [SampleOuterLoop.machine,relocate_calls];exact sample_rearm_calls d p
 | next | done=>simp [SampleOuterLoop.machine,stackCalls,sampleCalls]
theorem sample_main_calls (d:ℕ) (p:SampleMainPhase d):stackCalls (sampleMain d p)≤sampleCalls d:=by
 cases p with
 | run p=>rw [sampleMain,main,relocate_calls];exact sample_loop_calls d p
 | seed | done=>simp [sampleMain,main,stackCalls,sampleCalls]
theorem sample_calls (j:SampleBank d↪X) (side:Bool) (q:SamplePhase d):
    stackCalls (sampleMachine j side q)≤sampleCalls d+1:=
  FramedPark.stack_calls (sampleLayout j side) (sampleMain d) sampleKeep (sampleCalls d) (sample_main_calls d) q
end AdaptiveRationalHost
end SharpSparseBases.Algorithm.Binary
