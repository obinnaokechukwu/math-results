module
public import SharpSparseBases.AlgorithmMachineAdaptiveFamilyCompact
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget
variable {d:ℕ} {X P Q:Type} [DecidableEq X]
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem source_axis_pos (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (seed:∀i,Z i)
    (hC:0<C) (hN:0<N) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hE:∀c,inc c≠[]):
    ∀i,0<axisSizes R N order i:=by
  have hc:=hE ⟨0,hC⟩
  obtain ⟨q,hq⟩:=List.exists_mem_of_ne_nil _ hc
  have hR:0<R:=Nat.zero_lt_of_lt q.1.isLt
  intro i
  refine Fin.cases hR (fun j=>?_) i
  change 0<Fin.lastCases N (fun i=>(order i).length) j
  refine Fin.lastCases ?_ (fun k=>?_) j
  · simpa only [Fin.lastCases_last] using hN
  · rw [Fin.lastCases_castSucc]
    exact List.length_pos_of_mem (ho k (seed k))

/-! The original compact source endpoint with both real branch programs
explicit. The premises are precisely the actual per-current-residual
source-pivot and source-sample executions; no supplied candidate queue,
selection, feedback, initial/future invariant, or free scratch reset. -/
theorem encoded_family_original_one_tape (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (p v:X) (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (save:X)
    (pivotM:Bool→Child (d:=d) (X:=X) P) (sampleM:Bool→Child (d:=d) (X:=X) Q)
    (pivotStart:Bool→P) (sampleStart:Bool→Q)
    (callsP callsS:ℕ) (hCallsP:∀side q,stackCalls (pivotM side q)≤callsP)
    (hCallsS:∀side q,stackCalls (sampleM side q)≤callsS)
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
      ∃t≤ordinaryClock d S Gtime (4+callsP+callsS),∃side z,
        ∃tape:TapeCfg (AdaptiveRationalHost.Alphabet d X) (AdaptiveRationalHost.Phase d (Phase d P Q)) (Option Bool),
        TrCfg (AdaptiveRationalHost.cfg none none z) tape ∧
        Ticks (TM1.step (tr (AdaptiveRationalHost.machine save gen (fun _=>start)))) t
          (packedTape (paddedBound d S)
          (AdaptiveRationalHost.cfg (some (.raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0))))))) none
            (rawOwners (RawRationalGlobal.input w N C sizes fr raw).stk))) tape ∧
        Ready side out ∅ z ∧
        z (roundSlot (.inner (DynamicLoop.swap side .current)))=Recount.sourceRow O out ∧
        z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C)):=by
  intro sizes qs S u w raw O req weights mid last E A I Ready generate Generated gen Gtime hBranch
  have hpos:=source_axis_pos order ho seed hC hN inc hE
  have genCalls:∀side q,stackCalls (gen side q)≤4+callsP+callsS:=by
    intro side q
    exact stack_calls e g he p v hp hv hpv side (pivotM side) (sampleM side) (pivotStart side) (sampleStart side)
      callsP callsS (hCallsP side) (hCallsS side) q
  have genRun:∀side current r s,r.Nonempty→Ready side current r s→
      ∃n≤Gtime,∃z,Ticks (TM2.step (gen side)) n ⟨some start,none,s⟩ ⟨none,none,z⟩ ∧ Generated side current r z:=by
    intro side current r s hr hReady
    obtain ⟨hP,hS⟩:=hBranch side current r s hr hReady
    exact encoded_clean_compact e g he p v hp hv hpv save side order ho hnd seed hR hZ hCN hsmall hN inc fr
      current r s hpos (pivotM side) (sampleM side) (pivotStart side) (sampleStart side) Tp Ts hReady hP hS
  exact encoded_clean_literal_source_one_tape save gen (fun _=>start) (4+callsP+callsS) genCalls order ho hnd seed hR hZ hC hCN hsmall hN inc hndInc hE
    fr mid last hn hrow (fun _=>rfl) rfl Gtime generate rfl genRun
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
