module
public import SharpSparseBases.AlgorithmMachineAuxiliaryIngressTape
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
theorem encoded_auxiliary_source_one_tape (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (p v:X) (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (save:X)
    (pivotM:Bool→Child (d:=d) (X:=X) P) (sampleM:Bool→Child (d:=d) (X:=X) Q)
    (pivotStart:Bool→P) (sampleStart:Bool→Q)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N)
    (hTwo:2≤N)
    (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hndInc:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
    (Tp Ts callsP callsS:ℕ) (hCallsP:∀side q,stackCalls (pivotM side q)≤callsP)
    (hCallsS:∀side q,stackCalls (sampleM side q)≤callsS):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let fr:=AuxiliaryHeader.fractions (d+2) N C
    let S0:=RawPadding.compactSize N C sizes qs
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
    let gen:=fun side=>AdaptiveFamilyCompose.machine e g he p v hp hv hpv side (pivotM side) (sampleM side) (pivotStart side) (sampleStart side)
    let _Gtime:=AdaptiveFamilyCompose.generatorBound d S Tp Ts
    (N≤C^(2*(d+2))→∀side current r (s:HostBank (d:=d) (X:=X)→List Bool),r.Nonempty→Ready side current r s→
       let singles:=TrialList.sourceBoxes O (allSingleTrials order E r mid last)
       let pivots:=TrialList.sourceBoxes O (allPivotTrials order E r mid last)
       let samples:=TrialList.sourceBoxes O (allSampleTrials order ho seed E N A r hN mid last)
       let s1:=Function.update s (singleKey g) (TrialList.queueWire singles)
       let s2:=Function.update s1 (pivotKey p) (TrialList.queueWire pivots)
       let s3:=Function.update s2 (candidateKey d X) (TrialList.queueWire samples)
       (∃t≤Tp,Ticks (TM2.step (pivotM side)) t ⟨some (pivotStart side),none,s1⟩ ⟨none,none,s2⟩) ∧
       (∃t≤Ts,Ticks (TM2.step (sampleM side)) t ⟨some (sampleStart side),none,s2⟩ ⟨none,none,s3⟩)) →
    ∃out,auxiliaryProgram order ho seed inc hN=some out ∧
      ∃t≤AuxiliaryIngress.auxTapeClock d S0 Tp Ts (4+callsP+callsS),∃flag z s,
        ∃tape:TapeCfg (AuxiliaryIngress.Alphabet (d:=d) (X:=X))
          (AuxiliaryIngress.Phase d (AdaptiveFamilyCompose.Phase d P Q)) (Option Bool),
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
  intro sizes qs fr S0 S u w raw O req weights mid last E A I Ready generate Generated gen Gtime hBranch
  have hn:∀i,0≤(fr i).numerator:=by
    intro i
    change 0 ≤ (if i.val=0 then (1:ℤ) else Int.ofNat (auxiliaryWeight (d+2) N C))
    split
    · decide
    · exact Int.natCast_nonneg _
  have hrow:(fr 0).value=1:=by simp [fr,AuxiliaryHeader.fractions,Fraction.value]
  have hmid:mid=fun _=>(auxiliaryWeight (d+2) N C:ℚ):=by
    funext i
    simp [mid,fr,AuxiliaryHeader.fractions,Fraction.value]
  have hlast:last=(auxiliaryWeight (d+2) N C:ℚ):=by
    simp [last,fr,AuxiliaryHeader.fractions,Fraction.value]
  obtain ⟨out,hOut,n,hnTick,flag,z,hRun,hResult⟩:=
    AdaptiveFamilyCompose.encoded_all_input_tm2 e g he p v hp hv hpv save pivotM sampleM pivotStart sampleStart
      order ho hnd seed hR hZ hC hCN hN inc hndInc hE fr hn hrow Tp Ts hBranch
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hwEq:u=RawPadding.chooseWidth (fun _=>P_common (d+2) S) N C sizes qs:=by simp [u,RawArithmeticBudget.weightedWidth,S,hLen]
  have hFit:=RawPadding.chooseWidth_fit (fun _=>P_common (d+2) S) N C sizes qs (by omega)
  rw [←hwEq] at hFit
  have hpow:(2:ℕ)^u≤2^w:=Nat.pow_le_pow_right (by decide) (by unfold w;omega)
  have hw:0<w:=by unfold w;omega
  obtain ⟨M,hM,s,hMain,hProj,hFrame⟩:=AuxiliaryIngress.encoded_attach save gen (fun _=>AdaptiveFamilyCompose.start)
    w N C sizes raw hw hTwo (hFit.2.1.trans_le hpow) (hFit.2.2.2.2.1.trans_le hpow)
    hC (hFit.2.2.1.trans_le hpow) (hFit.2.2.2.2.2.1.trans_le hpow) (hFit.2.2.2.2.2.2.1.trans_le hpow) n flag z hRun
  have hW:w≤AuxiliaryHeader.widthBudget d S0:=by
    have H:=AuxiliaryHeader.actual_width_bound N sizes qs
    dsimp only at H
    rw [hLen] at H
    exact H
  have hL:AuxiliaryIngress.inputSize w N C sizes (SparseRepresentatives.inputWire raw)≤AuxiliaryIngress.auxInputBound d S0:=by
    have H:=AuxiliaryIngress.input_compact N sizes qs
    simpa [hLen] using H
  have hS:S≤AuxiliaryHeader.augmentedBudget (d+2) S0:=AuxiliaryHeader.augmented_bound N C sizes qs
  have hM' : M≤AuxiliaryIngress.auxRawClock d S0 Tp Ts:=by
    apply hM.trans
    unfold AuxiliaryIngress.auxRawClock
    have H:=AuxiliaryIngress.ingress_mono d hL hW
    have H':=hnTick.trans (AuxiliaryIngress.all_clock_mono d Tp Ts hS)
    omega
  have hbnd:Bounded (AuxiliaryIngress.input (X:=X) (G:=AdaptiveFamilyCompose.Phase d P Q) w N C sizes
      (SparseRepresentatives.inputWire raw)).stk (AuxiliaryIngress.auxInputBound d S0):=
    fun k=>(AuxiliaryIngress.input_bound w N C sizes _ k).trans hL
  have hc:∀side q,stackCalls (gen side q)≤4+callsP+callsS:=by
    intro side q
    exact AdaptiveFamilyCompose.stack_calls e g he p v hp hv hpv side (pivotM side) (sampleM side)
      (pivotStart side) (sampleStart side) callsP callsS (hCallsP side) (hCallsS side) q
  obtain ⟨tape,t,ht,hrel,hExec⟩:=translate_run (AuxiliaryIngress.machine save gen (fun _=>AdaptiveFamilyCompose.start))
    hMain (packedTape_related _ _ hbnd) _ _ hbnd (AuxiliaryIngress.stack_calls save gen _ _ hc)
  refine ⟨out,?_,t,ht.trans ?_,flag,z,s,tape,hrel,hExec,hProj,hFrame,hResult⟩
  · rw [←AdaptiveFamilyCompose.auxiliary_specialization order ho seed inc hN,←hmid,←hlast]
    exact hOut
  · dsimp only [AuxiliaryIngress.auxTapeClock]
    gcongr
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
