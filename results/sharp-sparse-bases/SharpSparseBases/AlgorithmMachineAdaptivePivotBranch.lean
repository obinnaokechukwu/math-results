module
public import SharpSparseBases.AlgorithmMachineAdaptivePivotSource
public import SharpSparseBases.AlgorithmMachineAdaptiveFamilyOriginal
public import SharpSparseBases.AlgorithmMachinePivotAllAttemptsTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace AdaptivePivotFiniteInstances
noncomputable section
deriving instance Fintype for LengthTupleEncode.Phase
deriving instance Fintype for LengthOdometerLoop.Phase
deriving instance Fintype for PivotRawParams.Phase
deriving instance Fintype for PivotRawStatic.Phase
deriving instance Fintype for PivotRawPrepared.Phase
end
end AdaptivePivotFiniteInstances
namespace AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget
variable {d:ℕ} {X:Type} [DecidableEq X] {R N C:ℕ} {Z:Fin d→Type}
variable [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [DecidableEq X] in
theorem pivot_calls (j:PivotRawPrepared.Bank d↪X) (side:Bool) (q:PivotPhase d):
    stackCalls (pivotMachine j side q)≤5:=
  FramedPark.stack_calls (pivotLayout j side) PivotRawPrepared.machine pivotKeep 4 PivotRawPrepared.stack_calls q
theorem pivot_branch_ready (j:PivotRawPrepared.Bank d↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (hDisjoint:∀k,j k≠g (.scan .out)) (save:X) (hSave:g (.scan .out)≠save) (side:Bool)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup) (seed:∀i,Z i)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2)))
    (hC:0<C) (hN:0<N) (hE:∀c,inc c≠[]) (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1)
    (current:GridBox R N Z) (r:Finset (Fin C)) (s:Bank d X→List Bool):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=weightedWidth N sizes qs fr
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let E:=orderedThin inc
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    let singles:=TrialList.sourceBoxes O (allSingleTrials order E r mid last)
    let pivots:=TrialList.sourceBoxes O (allPivotTrials order E r mid last)
    let s1:=Function.update s (AdaptiveFamilyCompose.singleKey g) (TrialList.queueWire singles)
    let s2:=Function.update s1 (AdaptiveFamilyCompose.pivotKey (j (PivotRawPrepared.outKey d))) (TrialList.queueWire pivots)
    ready save (cleanInvariant (X:=X) order inc fr (2*u+1)) O u
      (common fr) (RawRationalCosts.values sizes fr) req side current r s→
    ∃t≤pivotParkP d S,Ticks (TM2.step (pivotMachine j side)) t
      ⟨some (pivotStart d),none,s1⟩ ⟨none,none,s2⟩:=by
  intro sizes qs S u O req E mid last singles pivots s1 s2 h
  have hReady:ready save (literalInvariant (X:=X) order inc fr (2*u+1)) O u
    (common fr) (RawRationalCosts.values sizes fr) req side current r s:=
    ⟨h.1.1,h.2⟩
  have hReady':ready save (literalInvariant (X:=X) order inc fr (2*u+1)) O u
    (common fr) (RawRationalCosts.values sizes fr) req side current r s1:=
    AdaptiveFamilyCompose.ready_scratch_update save (g (.scan .out)) hSave order inc fr u side current r s hReady
      (TrialList.queueWire singles)
  have hScratch:∀k,s1 (.inr (.inr (j k)))=[]:=by
    intro k
    change Function.update s (AdaptiveFamilyCompose.singleKey g) (TrialList.queueWire singles) (.inr (.inr (j k)))=[]
    unfold AdaptiveFamilyCompose.singleKey
    rw [Function.update_of_ne (fun e=>hDisjoint k (Sum.inr.inj (Sum.inr.inj e)))]
    exact h.1.2 (j k)
  exact pivot_dynamic_parked j save side order ho hnd inc fr hR hZ hCN hsmall
    (AdaptiveFamilyCompose.source_axis_pos order ho seed hC hN inc hE) hn hrow current r s1 hReady' hScratch
end AdaptiveRationalHost
end SharpSparseBases.Algorithm.Binary
