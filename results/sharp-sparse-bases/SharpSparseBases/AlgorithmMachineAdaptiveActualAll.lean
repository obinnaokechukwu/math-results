module
public import SharpSparseBases.AlgorithmMachineAdaptiveSampleBranch
public import SharpSparseBases.AlgorithmMachineAdaptiveActualPivot
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
variable {d:ℕ} {X:Type} [DecidableEq X]
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_actual_all_one_tape (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (j:PivotRawPrepared.Bank d↪X) (v:X) (hDisjoint:∀k,j k≠g (.scan .out))
    (hv:g (.scan .out)≠v) (hpv:j (PivotRawPrepared.outKey d)≠v)
    (save:X) (hSave:g (.scan .out)≠save)
    (hpSave:j (PivotRawPrepared.outKey d)≠save)
    (js:SampleBank d↪X) (hSampleDisjoint:∀k,js k≠g (.scan .out))
    (hSamplePivot:∀k,js k≠j (PivotRawPrepared.outKey d))
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N)
    (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hndInc:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
    (fr:Fin (d+2)→Fraction) (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1)
    :
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let p:=j (PivotRawPrepared.outKey d)
    let hp: g (.scan .out)≠p:=(hDisjoint (PivotRawPrepared.outKey d)).symm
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
    let I:=cleanInvariant (X:=X) order inc fr w
    let Ready:=ready (C:=C) save I O u (common fr) weights req
    let generate:=sourceGenerator order ho seed inc N hN mid last
    let _Generated:=generated save I O u (common fr) weights req generate
    let gen:=fun side=>machine e g he p v hp hv hpv side (pivotMachine j side) (sampleMachine js side) (pivotStart d) (sampleStart d)
    let _Gtime:=generatorBound d S Tp Ts
    ∃out,guardedRationalProgram order ho seed inc hN mid last=some out ∧
      ∃t≤allInputClock d S Tp Ts 5 (sampleCalls d+1),∃flag z,
        ∃tape:TapeCfg (AdaptiveRationalHost.Alphabet d X) (AdaptiveRationalHost.Phase d (Phase d (PivotPhase d) (SamplePhase d))) (Option Bool),
        TrCfg (AdaptiveRationalHost.cfg none flag z) tape ∧
        Ticks (TM1.step (tr (AdaptiveRationalHost.machine save gen (fun _=>start)))) t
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
  intro sizes qs S p hp Tp Ts u w raw O req weights mid last I Ready generate Generated gen Gtime
  apply encoded_actual_pivot_one_tape e g he j v hDisjoint hv hpv save hSave
    (sampleMachine js) (fun _=>sampleStart d) (sampleCalls d+1) (sample_calls js)
    order ho hnd seed hR hZ hC hCN hN inc hndInc hE fr hn hrow Ts
  intro hsmall side current r s hr hReady
  exact sample_branch_ready js g p hSampleDisjoint hSamplePivot save hSave hpSave side order ho hnd seed
    inc fr hR hZ hCN hsmall hC hN hE current r hr s hReady
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
