module
public import SharpSparseBases.AlgorithmMachineCompactWeightedHost
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactWeightedHost
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveFamilyCompose AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
variable {d:ℕ} 
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem encoded_compact_all_tm2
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
    let _raw:=SparseExpand.encodeBinary w qs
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
    let rawCompact:=CompactIngress.compactInput N sizes qs fr
    let v:=UnaryHornerCircuit.evalFrom CompactWidthHorner.gates 0 (CompactWidthHorner.seed (P d) (L d) rawCompact.length)
    ∃out,guardedRationalProgram order ho seed inc hN mid last=some out ∧
      ∃t≤totalClock d rawCompact.length,∃flag z,
        Ticks (TM2.step (machine d (L d))) t
          (initial d (L d) rawCompact) (finalCfg none flag z v) ∧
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
           z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C))))  :=by
  intro sizes qs S Tp Ts u w raw O req weights mid last I Ready generate Generated Gtime rawCompact v
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hSize:rawCompact.length=S:=by
    unfold rawCompact S
    rw [CompactIngress.compactInput_length,hLen]
  obtain ⟨a,ha,hA⟩:=ingress_run N sizes qs fr
  let padded:=RawHeader.wireFrom (RawRationalReady.headerFields w N C sizes fr) 0++SparseRepresentatives.inputWire raw
  have hA':Ticks (TM2.step (machine d (L d))) a (initial d (L d) rawCompact) (afterIngress padded v):=by
    rw [hLen] at hA
    exact hA
  obtain ⟨out,ho',b,hb,flag,z,hB,hspec⟩:=encoded_canonical_all_tm2 order ho hnd seed hR hZ hC hCN hN inc hndInc hE fr hn hrow
  have hB':Ticks (TM2.step (actualMachine d)) b (AdaptiveRationalHost.cfg (some (hostStart d)) none (hostOwners padded)) (AdaptiveRationalHost.cfg none flag z):=by
    change Ticks (TM2.step (actualMachine d)) b (AdaptiveRationalHost.cfg (some (hostStart d)) none
      (AdaptiveRationalHost.rawOwners (X:=ActualFrame d) (RawRationalGlobal.input w N C sizes fr raw).stk)) (AdaptiveRationalHost.cfg none flag z) at hB
    rw [host_input_eq] at hB
    exact hB
  refine ⟨out,ho',a+(b+1),?_,flag,z,ticks_join hA' (host_run padded v b flag z hB'),hspec⟩
  unfold totalClock
  rw [hSize]
  change a≤CompactIngressMachine.clock (P d) rawCompact.length at ha
  rw [hSize] at ha
  change b≤allInputRawClock d S (pivotParkP d S) (sampleParkP d S) at hb
  exact (Nat.add_le_add ha (Nat.add_le_add_right hb 1)).trans_eq (by omega)
end SharpSparseBases.Algorithm.Binary.CompactWeightedHost
