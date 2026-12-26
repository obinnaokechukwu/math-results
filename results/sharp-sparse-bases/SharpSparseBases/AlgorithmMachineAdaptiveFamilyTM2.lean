module
public import SharpSparseBases.AlgorithmMachineAdaptiveFamilyOriginal
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget
variable {d:ℕ} {X P Q:Type} [DecidableEq X]
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_family_original_tm2 (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (p v:X) (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (save:X)
    (pivotM:Bool→Child (d:=d) (X:=X) P) (sampleM:Bool→Child (d:=d) (X:=X) Q)
    (pivotStart:Bool→P) (sampleStart:Bool→Q)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N)
    (hsmall:N≤C^(2*(d+2))) (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hndInc:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
    (fr:Fin (d+2)→Fraction) (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1)
    (Tp Ts:ℕ):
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
    let E:=orderedThin inc
    let A:=actualA (sourceVolume (R:=R) (Z:=Z)) E
    let I:=cleanInvariant (X:=X) order inc fr w
    let Ready:=ready save I O u (common fr) weights req
    let generate:=sourceGenerator order ho seed inc N hN mid last
    let _Generated:=generated save I O u (common fr) weights req generate
    let gen:=fun side=>machine e g he p v hp hv hpv side (pivotM side) (sampleM side) (pivotStart side) (sampleStart side)
    let Gtime:=generatorBound d S Tp Ts
    (∀side current r (s:HostBank (d:=d) (X:=X)→List Bool),r.Nonempty→Ready side current r s→
       let singles:=TrialList.sourceBoxes O (allSingleTrials order E r mid last)
       let pivots:=TrialList.sourceBoxes O (allPivotTrials order E r mid last)
       let samples:=TrialList.sourceBoxes O (allSampleTrials order ho seed E N A r hN mid last)
       let s1:=Function.update s (singleKey g) (TrialList.queueWire singles)
       let s2:=Function.update s1 (pivotKey p) (TrialList.queueWire pivots)
       let s3:=Function.update s2 (candidateKey d X) (TrialList.queueWire samples)
       (∃t≤Tp,Ticks (TM2.step (pivotM side)) t ⟨some (pivotStart side),none,s1⟩ ⟨none,none,s2⟩) ∧
       (∃t≤Ts,Ticks (TM2.step (sampleM side)) t ⟨some (sampleStart side),none,s2⟩ ⟨none,none,s3⟩)) →
    ∃out,sourceProgram order ho seed inc N hN mid last=some out ∧
      ∃t≤totalBound d S Gtime,∃side z,
        Ticks (TM2.step (AdaptiveRationalHost.machine save gen (fun _=>start))) t
          (AdaptiveRationalHost.cfg (some (.raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0))))))) none
            (rawOwners (RawRationalGlobal.input w N C sizes fr raw).stk))
          (AdaptiveRationalHost.cfg none none z) ∧
        Ready side out ∅ z ∧
        z (roundSlot (.inner (DynamicLoop.swap side .current)))=Recount.sourceRow O out ∧
        z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C)):=by
  intro sizes qs S u w raw O req weights mid last E A I Ready generate Generated gen Gtime hBranch
  have hpos:=source_axis_pos order ho seed hC hN inc hE
  have genRun:∀side current r s,r.Nonempty→Ready side current r s→
      ∃n≤Gtime,∃z,Ticks (TM2.step (gen side)) n ⟨some start,none,s⟩ ⟨none,none,z⟩ ∧ Generated side current r z:=by
    intro side current r s hr hReady
    obtain ⟨hP,hS⟩:=hBranch side current r s hr hReady
    exact encoded_clean_compact e g he p v hp hv hpv save side order ho hnd seed hR hZ hCN hsmall hN inc fr
      current r s hpos (pivotM side) (sampleM side) (pivotStart side) (sampleStart side) Tp Ts hReady hP hS
  obtain ⟨out,hout,n,hn',side,z,hRun,hReady,hMask,hResidual⟩:=
    encoded_original_source save gen (fun _=>start) order ho hnd seed hR hZ hC hCN hsmall hN inc hndInc hE
      fr mid last hn hrow (fun _=>rfl) rfl I Gtime (clean_preserved order inc fr w) generate rfl
      (clean_init order inc fr w) genRun
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hZ':∀i,(order i).length≤N:=fun i=>(order_length_card order ho hnd i).trans_le (hZ i)
  have hC':C≤ambientBound d S:=ambient_source N C sizes qs fr hLen hsmall (axisSizes_le order hR hZ') hCN
  have hF:=compact_source_round_bound order ho hnd hR hZ hCN hsmall inc fr
  have htime:n≤totalBound d S Gtime:=by
    have H:AdaptiveScheduler.loopClock C C Gtime (RoundFeedbackKernel.sourceRoundBound (C:=C) (R:=R) (N:=N) u order weights req O.length)
      ≤AdaptiveScheduler.loopClock (ambientBound d S) (ambientBound d S) Gtime (roundBound d S):=by
      unfold AdaptiveScheduler.loopClock
      gcongr
    change n≤RawRationalGlobal.polyPrice d (paddedBound d S)+AdaptiveScheduler.loopClock C C Gtime
      (RoundFeedbackKernel.sourceRoundBound (C:=C) (R:=R) (N:=N) u order weights req O.length)+1 at hn'
    unfold totalBound
    omega
  exact ⟨out,hout,n,htime,side,z,hRun,hReady,hMask,hResidual⟩
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
