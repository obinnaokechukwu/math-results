module
public import SharpSparseBases.AlgorithmMachineCompactWeightedOrdinary
public import SharpSparseBases.AlgorithmMachineGuardedSourceCover
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactWeightedHost
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveFamilyCompose AdaptiveRationalHost
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem encoded_compact_weighted_polynomial (d:ℕ):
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
      (∀a,boxCovers (fun c=>(inc c).toFinset) out a) ∧
      ∃t≤M*(rawCompact.length+1)^k,∃flag z,
        ∃ tape:TapeCfg Alphabet (Phase d (L d)) (Option Bool),
        TrCfg (finalCfg none flag z v) tape ∧
        Ticks (TM1.step (tr (machine d (L d)))) t (packedTape rawCompact.length (initial d (L d) rawCompact)) tape ∧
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
           z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C))))    :=by
  obtain ⟨M,k,hpoly⟩:=compact_ordinary_polynomial d
  refine ⟨M,k,?_⟩
  intro R N C Z _ _ order ho hnd seed hR hZ hC hCN hN inc hndInc hE fr hn hrow
    sizes qs S Tp Ts u w raw O req weights mid last I Ready generate Generated Gtime rawCompact v
  obtain ⟨out,he,t,ht,flag,z,tape,hRel,hRun,hspec⟩:=encoded_compact_all_one_tape order ho hnd seed hR hZ hC hCN hN inc hndInc hE fr hn hrow
  have hmid:∀i,0≤mid i:=by intro i;exact div_nonneg (by exact_mod_cast hn i.castSucc.succ) (by positivity)
  have hlast:0≤last:=div_nonneg (by exact_mod_cast hn (Fin.last (d+1))) (by positivity)
  have hcover:=guardedProgram_output_covers order ho seed inc hN hE mid last hmid hlast out he
  exact ⟨out,he,hcover,t,ht.trans (hpoly rawCompact.length),flag,z,tape,hRel,hRun,hspec⟩
end SharpSparseBases.Algorithm.Binary.CompactWeightedHost
