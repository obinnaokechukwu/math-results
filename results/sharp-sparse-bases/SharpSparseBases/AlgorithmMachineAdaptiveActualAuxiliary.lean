module
public import SharpSparseBases.AlgorithmMachineAuxiliarySourceTape
public import SharpSparseBases.AlgorithmMachineAdaptiveActualAll
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget
variable {d:ℕ} {X:Type} [DecidableEq X]
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
open RawLargeSource
theorem encoded_actual_auxiliary_one_tape (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (j:PivotRawPrepared.Bank d↪X) (v:X)
    (hDisjoint:∀k,j k≠g (.scan .out)) (hv:g (.scan .out)≠v) (hpv:j (PivotRawPrepared.outKey d)≠v)
    (save:X) (hSave:g (.scan .out)≠save) (hpSave:j (PivotRawPrepared.outKey d)≠save)
    (js:SampleBank d↪X) (hSampleDisjoint:∀k,js k≠g (.scan .out))
    (hSamplePivot:∀k,js k≠j (PivotRawPrepared.outKey d))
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
    let p:=j (PivotRawPrepared.outKey d)
    let hp:g (.scan .out)≠p:=(hDisjoint _).symm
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
    let gen:=fun side=>AdaptiveFamilyCompose.machine e g he p v hp hv hpv side (pivotMachine j side) (sampleMachine js side) (pivotStart d) (sampleStart d)
    let _Gtime:=AdaptiveFamilyCompose.generatorBound d S Tp Ts
    ∃out,auxiliaryProgram order ho seed inc hN=some out ∧
      ∃t≤AuxiliaryIngress.auxTapeClock d S0 Tp Ts (4+5+(sampleCalls d+1)),∃flag z s,
        ∃tape:TapeCfg (AuxiliaryIngress.Alphabet (d:=d) (X:=X))
          (AuxiliaryIngress.Phase d (AdaptiveFamilyCompose.Phase d (PivotPhase d) (SamplePhase d))) (Option Bool),
        TrCfg ⟨none,flag,s⟩ tape ∧
        Ticks (TM1.step (tr (AuxiliaryIngress.machine save gen (fun _=>AdaptiveFamilyCompose.start)))) t
          (packedTape (AuxiliaryIngress.auxInputBound d S0)
            (AuxiliaryIngress.input w N C sizes (SparseRepresentatives.inputWire raw))) tape ∧
        project (AuxiliaryIngress.hostLayout d X) s=z ∧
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
  intro sizes qs fr S0 S p hp Tp Ts u w raw O req weights mid last I Ready generate Generated gen Gtime
  have hn:∀i,0≤(fr i).numerator:=by
    intro i
    change 0 ≤ (if i.val=0 then (1:ℤ) else Int.ofNat (auxiliaryWeight (d+2) N C))
    split
    · decide
    · exact Int.natCast_nonneg _
  have hrow:(fr 0).value=1:=by simp [fr,AuxiliaryHeader.fractions,Fraction.value]
  apply encoded_auxiliary_source_one_tape e g he p v hp hv hpv save
    (pivotMachine j) (sampleMachine js) (fun _=>pivotStart d) (fun _=>sampleStart d)
    order ho hnd seed hR hZ hC hCN hTwo hN inc hndInc hE Tp Ts 5 (sampleCalls d+1)
    (pivot_calls j) (sample_calls js)
  intro hsmall side current r s hr hReady
  exact ⟨pivot_branch_ready j g hDisjoint save hSave side order ho hnd seed inc fr
    hR hZ hCN hsmall hC hN hE hn hrow current r s hReady,
    sample_branch_ready js g p hSampleDisjoint hSamplePivot save hSave hpSave side order ho hnd seed
      inc fr hR hZ hCN hsmall hC hN hE current r hr s hReady⟩
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
