module
public import SharpSparseBases.AlgorithmMachineAuxiliaryCompactActualTM2
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveFamilyCompose AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
theorem encoded_compact_auxiliary_polynomial (d:ℕ):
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
    let _raw:=SparseExpand.encodeBinary w qs
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let weights:=RawRationalCosts.values sizes fr
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    let I:=cleanInvariant (X:=ActualFrame d) order inc fr w
    let Ready:=ready (C:=C) (actualSave d) I O u (common fr) weights req
    let compact:=sourceWire N C sizes qs
    ∃out,auxiliaryProgram order ho seed inc hN=some out ∧
      ∃t≤M*(S0+1)^k,∃flag z s final,
        ∃tape:TapeCfg (@MainAlphabet d) (MainPhase d) (Option Bool),
        TrCfg ⟨none,flag,final⟩ tape ∧
        Ticks (TM1.step (tr (mainMachine d))) t (packedTape S0 (mainInput d compact)) tape ∧
        project (mainHostLayout d) final=s ∧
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
  obtain ⟨M,k,hpoly⟩:=compact_auxiliary_tape_poly d
  refine ⟨M,k,?_⟩
  intro R N C Z _ _ order ho hnd seed hR hZ hC hCN hTwo hN inc hndInc hE
    sizes qs fr S0 S u w raw O req weights mid last I Ready compact
  let ell:=Nat.log 2 (auxiliaryWeight (d+2) N C)
  have hS:S≤AuxiliaryHeader.augmentedBudget (d+2) S0:=AuxiliaryHeader.augmented_bound N C sizes qs
  have hEll:ell≤AuxiliaryHeader.logBudget (d+2) S0:=
    (Nat.log_le_self 2 _).trans (AuxiliaryHeader.weight_bound (d+2) N C sizes qs)
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hw:w≤AuxiliaryHeader.widthBudget d S0:=by
    have H:=AuxiliaryHeader.actual_width_bound N sizes qs
    dsimp only at H
    rw [hLen] at H
    exact H
  obtain ⟨out,hout,n,hn,flag,z,s,final,hRun,hFinal,hProj,hFrame,hResult⟩:=
    encoded_compact_auxiliary_tm2 order ho hnd seed hR hZ hC hCN hTwo hN inc hndInc hE
  have hBound:Bounded (mainInput d compact).stk S0:=by
    have H:compact.length=S0:=sourceWire_length N C sizes qs
    rw [←H]
    exact main_input_bound d compact
  obtain ⟨tape,t,ht,hRel,hExec⟩:=translate_run (mainMachine d) hRun (packedTape_related _ _ hBound)
    _ (mainCallMax d) hBound (main_calls d)
  refine ⟨out,hout,t,ht.trans ?_,flag,z,s,final,tape,hRel,hExec,hFinal,hProj,hFrame,hResult⟩
  rw [Nat.mul_comm n (mainCallMax d)]
  exact (show n*(1+mainCallMax d*(2*(S0+mainCallMax d*n)+3))≤_ by gcongr).trans (hpoly S0 S ell w hS hEll hw)
end SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
