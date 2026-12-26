module
public import SharpSparseBases.AlgorithmMachineAdaptiveActualFrame
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
variable {d:ℕ} 
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_canonical_all_one_tape
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N)
    (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hndInc:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
    (fr:Fin (d+2)→Fraction) (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1)
    :
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let Tp:=pivotParkP d S
    let Ts:=sampleParkP d S
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let w:=2*u+1
    let raw:=SparseExpand.encodeBinary w qs
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let weights:=RawRationalCosts.values sizes fr
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    let I:=cleanInvariant (X:=ActualFrame d) order inc fr w
    let Ready:=ready (C:=C) (actualSave d) I O u (common fr) weights req
    let generate:=sourceGenerator order ho seed inc N hN mid last
    let _Generated:=generated (actualSave d) I O u (common fr) weights req generate
    let _Gtime:=generatorBound d S Tp Ts
    ∃out,guardedRationalProgram order ho seed inc hN mid last=some out ∧
      ∃t≤allInputClock d S Tp Ts 5 (sampleCalls d+1),∃flag z,
        ∃tape:TapeCfg (AdaptiveRationalHost.Alphabet d (ActualFrame d)) (AdaptiveRationalHost.Phase d (Phase d (PivotPhase d) (SamplePhase d))) (Option Bool),
        TrCfg (AdaptiveRationalHost.cfg none flag z) tape ∧
        Ticks (TM1.step (tr (actualMachine d))) t
          (packedTape (paddedBound d S)
          (AdaptiveRationalHost.cfg (some (.raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0))))))) none
            (rawOwners (RawRationalGlobal.input w N C sizes fr raw).stk))) tape ∧
        ((C^(2*(d+2))<N ∧ flag=some true ∧
           z (.inl (.ready (.raw (.guard (RawGuard.guardSlot (.reps .output))))))=
              SparseRepresentatives.requestWire ((heads (List.ofFn inc)).map (encodedHead w order)) ∧
           (∀j,(∀k,j≠.inl (.ready (.raw (.guard k))))→z j=[]) ∧
           out=headsBox (List.ofFn inc) ∧
           (∀p∈heads (List.ofFn inc),(encodedHead w order p).map value=Recount.sourceCell O p) ∧
           (∀c,∃p∈inc c,p.1∈out.rows ∧ (∀i,p.2.1 i∈out.middle i) ∧ p.2.2∈out.last) ∧
           gridBoxCost mid last out≤(C:ℚ)*(1+(∑i,mid i)+last)) ∨
         (N≤C^(2*(d+2)) ∧ flag=none ∧ ∃side,Ready side out ∅ z ∧
           z (roundSlot (.inner (DynamicLoop.swap side .current)))=Recount.sourceRow O out ∧
           z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C)))) :=by
  exact encoded_actual_all_one_tape (actualClass d) (actualSingle d) (actualClass_disjoint d)
    (actualPivot d) (actualRev d) (actualPivot_disjoint d) (actual_single_rev d) (actual_pivot_rev d)
    (actualSave d) (actual_single_save d) (actual_pivot_save d)
    (actualSample d) (actualSample_disjoint d) (actualSample_pivot d)
    order ho hnd seed hR hZ hC hCN hN inc hndInc hE fr hn hrow
theorem encoded_canonical_auxiliary_one_tape
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N)
    (hTwo:2≤N)
    (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hndInc:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
:
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let fr:=AuxiliaryHeader.fractions (d+2) N C
    let S0:=RawPadding.compactSize N C sizes qs
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let Tp:=pivotParkP d S
    let Ts:=sampleParkP d S
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let w:=2*u+1
    let raw:=SparseExpand.encodeBinary w qs
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let weights:=RawRationalCosts.values sizes fr
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    let I:=cleanInvariant (X:=ActualFrame d) order inc fr w
    let Ready:=ready (C:=C) (actualSave d) I O u (common fr) weights req
    let generate:=sourceGenerator order ho seed inc N hN mid last
    let _Generated:=generated (actualSave d) I O u (common fr) weights req generate
    let _Gtime:=AdaptiveFamilyCompose.generatorBound d S Tp Ts
    ∃out,auxiliaryProgram order ho seed inc hN=some out ∧
      ∃t≤AuxiliaryIngress.auxTapeClock d S0 Tp Ts (4+5+(sampleCalls d+1)),∃flag z s,
        ∃tape:TapeCfg (AuxiliaryIngress.Alphabet (d:=d) (X:=ActualFrame d))
          (AuxiliaryIngress.Phase d (AdaptiveFamilyCompose.Phase d (PivotPhase d) (SamplePhase d))) (Option Bool),
        TrCfg ⟨none,flag,s⟩ tape ∧
        Ticks (TM1.step (tr (actualAuxiliaryMachine d))) t
          (packedTape (AuxiliaryIngress.auxInputBound d S0)
            (AuxiliaryIngress.input w N C sizes (SparseRepresentatives.inputWire raw))) tape ∧
        project (AuxiliaryIngress.hostLayout d (ActualFrame d)) s=z ∧
        (∀j,(∀k,j≠AuxiliaryIngress.hostSlot k)→s j=[]) ∧
        ((C^(2*(d+2))<N ∧ flag=some true ∧
           z (.inl (.ready (.raw (.guard (RawGuard.guardSlot (.reps .output))))))=
              SparseRepresentatives.requestWire ((heads (List.ofFn inc)).map (encodedHead w order)) ∧
           (∀j,(∀k,j≠.inl (.ready (.raw (.guard k))))→z j=[]) ∧
           out=headsBox (List.ofFn inc) ∧
           (∀p∈heads (List.ofFn inc),(encodedHead w order p).map value=Recount.sourceCell O p) ∧
           (∀c,∃p∈inc c,p.1∈out.rows ∧ (∀i,p.2.1 i∈out.middle i) ∧ p.2.2∈out.last) ∧
           gridBoxCost mid last out≤(C:ℚ)*(1+(∑i,mid i)+last)) ∨
         (N≤C^(2*(d+2)) ∧ flag=none ∧ ∃side,Ready side out ∅ z ∧
           z (roundSlot (.inner (DynamicLoop.swap side .current)))=Recount.sourceRow O out ∧
           z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C)))) :=by
  exact encoded_actual_auxiliary_one_tape (actualClass d) (actualSingle d) (actualClass_disjoint d)
    (actualPivot d) (actualRev d) (actualPivot_disjoint d) (actual_single_rev d) (actual_pivot_rev d)
    (actualSave d) (actual_single_save d) (actual_pivot_save d)
    (actualSample d) (actualSample_disjoint d) (actualSample_pivot d)
    order ho hnd seed hR hZ hC hCN hTwo hN inc hndInc hE
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
