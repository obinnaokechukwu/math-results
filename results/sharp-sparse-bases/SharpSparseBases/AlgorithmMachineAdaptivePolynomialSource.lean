module
public import SharpSparseBases.AlgorithmMachineAdaptiveTotalPolynomial
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
theorem encoded_canonical_all_polynomial (d:ℕ):
    ∃M k:ℕ,∀ {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (_hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (_hR:R≤N) (_hZ:∀i,Fintype.card (Z i)≤N) (_hC:0<C) (_hCN:C≤N)
    (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (_hndInc:∀c,(inc c).Nodup) (_hE:∀c,inc c≠[])
    (fr:Fin (d+2)→Fraction) (_hn:∀i,0≤(fr i).numerator) (_hrow:(fr 0).value=1)
    ,
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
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
    ∃out,guardedRationalProgram order ho seed inc hN mid last=some out ∧
      ∃t≤M*(S+1)^k,∃flag z,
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
  obtain ⟨M,k,hpoly⟩:=actual_all_clock_poly d
  refine ⟨M,k,?_⟩
  intro R N C Z _ _ order ho hnd seed hR hZ hC hCN hN inc hndInc hE fr hn hrow sizes qs S u w raw O req weights mid last I Ready
  obtain ⟨out,hout,t,ht,flag,z,tape,hrel,hRun,hResult⟩:=
    encoded_canonical_all_one_tape order ho hnd seed hR hZ hC hCN hN inc hndInc hE fr hn hrow
  exact ⟨out,hout,t,ht.trans (hpoly S),flag,z,tape,hrel,hRun,hResult⟩
theorem encoded_canonical_auxiliary_polynomial (d:ℕ):
    ∃M k:ℕ,∀ {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (_hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (_hR:R≤N) (_hZ:∀i,Fintype.card (Z i)≤N) (_hC:0<C) (_hCN:C≤N)
    (_hTwo:2≤N)
    (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (_hndInc:∀c,(inc c).Nodup) (_hE:∀c,inc c≠[])
    ,
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let fr:=AuxiliaryHeader.fractions (d+2) N C
    let S0:=RawPadding.compactSize N C sizes qs
    let _S:=AxisCompactWidth.augmentedSize N C sizes qs fr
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
    ∃out,auxiliaryProgram order ho seed inc hN=some out ∧
      ∃t≤M*(S0+1)^k,∃flag z s,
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
  obtain ⟨M,k,hpoly⟩:=actual_auxiliary_clock_poly d
  refine ⟨M,k,?_⟩
  intro R N C Z _ _ order ho hnd seed hR hZ hC hCN hTwo hN inc hndInc hE sizes qs fr S0 S u w raw O req weights mid last I Ready
  have hS:S≤AuxiliaryHeader.augmentedBudget (d+2) S0:=AuxiliaryHeader.augmented_bound N C sizes qs
  obtain ⟨out,hout,t,ht,flag,z,s,tape,hrel,hRun,hProj,hFrame,hResult⟩:=
    encoded_canonical_auxiliary_one_tape order ho hnd seed hR hZ hC hCN hTwo hN inc hndInc hE
  exact ⟨out,hout,t,ht.trans (hpoly S0 S hS),flag,z,s,tape,hrel,hRun,hProj,hFrame,hResult⟩
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
