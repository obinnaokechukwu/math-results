module
public import SharpSparseBases.AlgorithmMachineAdaptivePolynomialSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
variable {d:ℕ} 
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_canonical_all_tm2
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
      ∃t≤allInputRawClock d S Tp Ts,∃flag z,
        Ticks (TM2.step (actualMachine d)) t
          (AdaptiveRationalHost.cfg (some (.raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0))))))) none
            (rawOwners (RawRationalGlobal.input w N C sizes fr raw).stk))
          (AdaptiveRationalHost.cfg none flag z) ∧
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
  intro sizes qs S Tp Ts u w raw O req weights mid last I Ready generate Generated Gtime
  apply encoded_all_input_tm2 (actualClass d) (actualSingle d) (actualClass_disjoint d)
    (actualPivot d (PivotRawPrepared.outKey d)) (actualRev d) (actualPivot_disjoint d _).symm
    (actual_single_rev d) (actual_pivot_rev d) (actualSave d)
    (pivotMachine (actualPivot d)) (sampleMachine (actualSample d)) (fun _=>pivotStart d) (fun _=>sampleStart d)
      order ho hnd seed hR hZ hC hCN hN inc hndInc hE fr hn hrow Tp Ts
  intro hsmall side current r state hr hReady
  exact ⟨pivot_branch_ready (actualPivot d) (actualSingle d) (actualPivot_disjoint d) (actualSave d)
    (actual_single_save d) side order ho hnd seed inc fr hR hZ hCN hsmall hC hN hE hn hrow current r state hReady,
    sample_branch_ready (actualSample d) (actualSingle d) (actualPivot d (PivotRawPrepared.outKey d))
      (actualSample_disjoint d) (actualSample_pivot d) (actualSave d) (actual_single_save d) (actual_pivot_save d)
      side order ho hnd seed inc fr hR hZ hCN hsmall hC hN hE current r hr state hReady⟩
theorem actual_generator_calls (d:ℕ) (side:Bool) (p:Phase d (PivotPhase d) (SamplePhase d)):
    stackCalls (actualGenerator d side p)≤4+5+(sampleCalls d+1):=
  stack_calls (actualClass d) (actualSingle d) (actualClass_disjoint d) (actualPivot d (PivotRawPrepared.outKey d)) (actualRev d)
    (actualPivot_disjoint d _).symm (actual_single_rev d) (actual_pivot_rev d) side
    (pivotMachine (actualPivot d) side) (sampleMachine (actualSample d) side) (pivotStart d) (sampleStart d)
    5 (sampleCalls d+1) (pivot_calls (actualPivot d) side) (sample_calls (actualSample d) side) p
theorem actual_machine_calls (d:ℕ) (p:AdaptiveRationalHost.Phase d (Phase d (PivotPhase d) (SamplePhase d))):
    stackCalls (actualMachine d p)≤callBound d (4+5+(sampleCalls d+1)):=
  AdaptiveRationalHost.stack_calls (actualSave d) (actualGenerator d) (fun _=>start) _ (actual_generator_calls d) p
theorem actual_raw_clock_le (d S:ℕ):
    allInputRawClock d S (pivotParkP d S) (sampleParkP d S)≤
      allInputClock d S (pivotParkP d S) (sampleParkP d S) 5 (sampleCalls d+1):=by
  unfold allInputRawClock allInputClock
  apply max_le_max
  · unfold AdaptiveRationalHost.ordinaryClock
    exact Nat.le_mul_of_pos_right _ (by positivity)
  · unfold largeClock
    exact Nat.le_mul_of_pos_right _ (by positivity)
theorem actual_all_raw_clock_poly (d:ℕ):SampleGroupAttempt.Poly1
    (fun S=>allInputRawClock d S (pivotParkP d S) (sampleParkP d S)):=
  SampleGroupAttempt.p_le (actual_all_clock_poly d) (actual_raw_clock_le d)
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
