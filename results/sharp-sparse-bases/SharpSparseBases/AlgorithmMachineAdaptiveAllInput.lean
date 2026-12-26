module
public import SharpSparseBases.AlgorithmMachineRawRationalLarge
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget
variable {d:ℕ} {X P Q:Type} [DecidableEq X]
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
open RawLargeSource
def guardedRationalProgram (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (seed:∀i,Z i)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ):Option (GridBox R N Z):=
  if N>C^(2*(d+2)) then individualRepresentatives (List.ofFn inc)
  else sourceProgram order ho seed inc N hN costMid costLast
theorem auxiliary_specialization (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (seed:∀i,Z i)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hN:0<N):
    guardedRationalProgram order ho seed inc hN (fun _=>(auxiliaryWeight (d+2) N C:ℚ)) (auxiliaryWeight (d+2) N C:ℚ)=
      auxiliaryProgram order ho seed inc hN:=rfl
def allInputClock (d S Tp Ts callsP callsS:ℕ):ℕ:=
  max (ordinaryClock d S (generatorBound d S Tp Ts) (4+callsP+callsS)) (largeClock d S (4+callsP+callsS))
theorem encoded_all_input_one_tape (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (p v:X) (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (save:X)
    (pivotM:Bool→Child (d:=d) (X:=X) P) (sampleM:Bool→Child (d:=d) (X:=X) Q)
    (pivotStart:Bool→P) (sampleStart:Bool→Q)
    (callsP callsS:ℕ) (hCallsP:∀side q,stackCalls (pivotM side q)≤callsP)
    (hCallsS:∀side q,stackCalls (sampleM side q)≤callsS)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N)
    (hN:0<N)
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
    let _Gtime:=generatorBound d S Tp Ts
    (N≤C^(2*(d+2))→∀side current r (s:HostBank (d:=d) (X:=X)→List Bool),r.Nonempty→Ready side current r s→
       let singles:=TrialList.sourceBoxes O (allSingleTrials order E r mid last)
       let pivots:=TrialList.sourceBoxes O (allPivotTrials order E r mid last)
       let samples:=TrialList.sourceBoxes O (allSampleTrials order ho seed E N A r hN mid last)
       let s1:=Function.update s (singleKey g) (TrialList.queueWire singles)
       let s2:=Function.update s1 (pivotKey p) (TrialList.queueWire pivots)
       let s3:=Function.update s2 (candidateKey d X) (TrialList.queueWire samples)
       (∃t≤Tp,Ticks (TM2.step (pivotM side)) t ⟨some (pivotStart side),none,s1⟩ ⟨none,none,s2⟩) ∧
       (∃t≤Ts,Ticks (TM2.step (sampleM side)) t ⟨some (sampleStart side),none,s2⟩ ⟨none,none,s3⟩)) →
    ∃out,guardedRationalProgram order ho seed inc hN mid last=some out ∧
      ∃t≤allInputClock d S Tp Ts callsP callsS,∃flag z,
        ∃tape:TapeCfg (AdaptiveRationalHost.Alphabet d X) (AdaptiveRationalHost.Phase d (Phase d P Q)) (Option Bool),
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
           z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C)))):=by
  intro sizes qs S u w raw O req weights mid last E A I Ready generate Generated gen Gtime hBranch
  by_cases hlarge:C^(2*(d+2))<N
  · have genCalls:∀side q,stackCalls (gen side q)≤4+callsP+callsS:=by
      intro side q
      exact stack_calls e g he p v hp hv hpv side (pivotM side) (sampleM side) (pivotStart side) (sampleStart side)
        callsP callsS (hCallsP side) (hCallsS side) q
    have hmid:∀i,0≤mid i:=by
      intro i
      exact div_nonneg (by exact_mod_cast hn i.castSucc.succ) (by positivity)
    have hlast:0≤last:=div_nonneg (by exact_mod_cast hn (Fin.last (d+1))) (by positivity)
    obtain ⟨t,ht,z,tape,hrel,hRun,hout,hFrame,hRank,hB,hCover,hCost⟩:=
      encoded_large_original_one_tape save gen (fun _=>start) (4+callsP+callsS) genCalls
        order ho hnd hR hZ hC hlarge inc hE fr mid last hmid hlast
    refine ⟨headsBox (List.ofFn inc),?_,t,ht.trans (le_max_right _ _),some true,z,tape,hrel,hRun,Or.inl
      ⟨hlarge,rfl,hout,hFrame,rfl,hRank,hCover,hCost⟩⟩
    simpa [guardedRationalProgram,hlarge] using hB
  · have hsmall:N≤C^(2*(d+2)):=by omega
    obtain ⟨out,hout,t,ht,side,z,tape,hrel,hRun,hReady,hMask,hRes⟩:=
      encoded_family_original_one_tape e g he p v hp hv hpv save pivotM sampleM pivotStart sampleStart
        callsP callsS hCallsP hCallsS order ho hnd seed hR hZ hC hCN hsmall hN inc hndInc hE fr hn hrow Tp Ts
        (hBranch hsmall)
    refine ⟨out,?_,t,ht.trans (le_max_left _ _),none,z,tape,hrel,hRun,
      Or.inr ⟨hsmall,rfl,side,hReady,hMask,hRes⟩⟩
    simpa [guardedRationalProgram,hlarge] using hout
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
