module
public import SharpSparseBases.AlgorithmMachineAdaptivePivotAlias
public import SharpSparseBases.AlgorithmMachinePivotRawPreparedCompact
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm PivotRawAttemptRoute PivotRawAttemptMachine
variable {d:ℕ} {X:Type} [DecidableEq X]
abbrev PivotPhase (d:ℕ):Type:=
  FramedPark.Phase (PivotRawPrepared.Bank d) (PivotRawPrepared.Phase d) pivotKeep
noncomputable def pivotMachine (j:PivotRawPrepared.Bank d↪X) (side:Bool):
    PivotPhase d→TM2.Stmt (Alphabet d X) (PivotPhase d) Register:=
  FramedPark.machine (pivotLayout j side) PivotRawPrepared.machine pivotKeep
def pivotStart (d:ℕ):PivotPhase d:=.run (.params (.copy (LocalRouteCopy.firstPhase (d+2))))
theorem pivot_parking (j:PivotRawPrepared.Bank d↪X) (side:Bool) (s:Bank d X→List Bool)
  (raw:RawBank d→List Bool) (out:List Bool) (n L:ℕ) (z:PivotRawPrepared.Bank d→List Bool)
  (hProjection:project (pivotLayout j side) s=(PivotRawPrepared.input raw).stk)
  (hL:Bounded (PivotRawPrepared.input raw).stk L)
  (hRun:Ticks (TM2.step PivotRawPrepared.machine) n (PivotRawPrepared.input raw) ⟨none,none,z⟩)
  (hOut:z (PivotRawPrepared.outKey d)=out)
  (hFrame:∀k,k≠.oneRev→k≠.sentinel→z (.raw k)=raw k)
  (hBlank:∀k,pivotKeep k=false→(PivotRawPrepared.input raw).stk k=[]):
  ∃t≤FramedPark.price (PivotRawPrepared.Bank d) L n 4,
    Ticks (TM2.step (pivotMachine j side)) t
      ⟨some (pivotStart d),none,s⟩
      ⟨none,none,Function.update s (AdaptiveFamilyCompose.pivotKey (j (PivotRawPrepared.outKey d))) out⟩:=by
  have hk:pivotKeep (PivotRawPrepared.outKey d)=true:=by simp [pivotKeep,PivotRawPrepared.outKey,PivotAttemptCycle.queueKey]
  have hy:∀k,pivotKeep k=true→k≠PivotRawPrepared.outKey d→z k=(PivotRawPrepared.input raw).stk k:=by
    intro k hp hn
    cases k with
    | raw k=>
      cases k with
      | oneRev | sentinel=>simp [pivotKeep,PivotRawPrepared.outKey,PivotAttemptCycle.queueKey] at hp
      | _=>exact hFrame _ (by intro e;cases e) (by intro e;cases e)
    | _=>simp [pivotKeep,hn] at hp
  have H:=FramedPark.encoded (pivotLayout j side) (fun _=>rfl) PivotRawPrepared.machine
    pivotKeep (.params (.copy (LocalRouteCopy.firstPhase (d+2)))) s
    (PivotRawPrepared.input raw).stk z none n L 4 (PivotRawPrepared.outKey d) out hProjection hL
    PivotRawPrepared.stack_calls hRun hk hOut hy hBlank
  exact H
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
