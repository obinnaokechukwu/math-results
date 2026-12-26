module
public import WindowTexActualSelectedFirstCuePacketMountedReadyInletWithCounterMaterial
public import WindowTexActualSelectedFirstCounterReadyThenDecisionAtReachedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual one mounted parent packet through the measured
first corrected readiness on the actual selected static prep.
Literal physical reserve k+10. Genuine parent rectangles from
its exact reset receipt; counter0 from the same observed cue
and raw all-lane custody, counter1 from the paid low row. -/
theorem texActualSelectedFirstCuePacketCorrectedReadyDecisionMeasuredMaterial {q a b p h k g u v : Nat}
    (hp : 0<p) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<h) (D : (Fin (k+1)→Bool)≃Fin h)
    (E : Fin p≃(Fin k→Fin g×Bool)) (hk : 0<k) (lane : Fin k) (filler : Fin g)
    (S : Table q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price row s K : Nat) (A1 Bp : Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
      (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (read : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (recordLeft : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Bool)
    (returned cueMode readyMode : Fin q)
    (ownsA ownsB writesA writesB : Int→Prop)
    (pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E lane filler
      S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB)
    (positive : 0<s) (Kroom : 8≤K) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+((k+10)+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+(((k+10)+1)*m-1))
    let scale:=texShortScale s
    let _N:=2^scale-2
    let ALo:=Bc-2-Int.ofNat (scale-1)
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E
      pack.reset pack.cue s (k+10) Bp →
    (∀ j<2^scale,∀ t<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (pack.cue.tapeA (A1+Int.ofNat (j*(K*m)+t)))))=decide (t=0)) →
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 →
    (∀ i<scale,let w:=pack.cue.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=scale)) →
    texSlotCounterValue scale (fun i=>F.digit (pack.cue.tapeB (ALo+Int.ofNat i)))=0 →
    TexActualSelectedFirstCuePacketMountedAllLaneMovingReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
      S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack →
    ∃ cost : Fin k→Nat,
      let paid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
      let ready:=run S pack.cue paid
      TexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
        S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
        ownsA ownsB writesA writesB pack cost ∧
      (∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (ready.tapeB (B0+Int.ofNat i))
        rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m)) ∧
      (∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
        (ready.tapeA (A1+Int.ofNat (K*m)+Int.ofNat i))))=decide (i=0)) ∧
      (∀ z,W+Int.ofNat m≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (ready.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))) ∧
      (∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 →
        decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (ready.tapeB z)=(1:Fin 2))=decide (z=Bc-1)) ∧
      (∀ l : Fin k,∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (ready.tapeB z) l.castSucc=false) ∧
      (∀ i<scale,let w:=ready.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=scale)) ∧
      texSlotCounterValue scale (fun i=>F.digit (ready.tapeB (ALo+Int.ofNat i)))=0 ∧
      (let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D E filler
        let H:=W+Int.ofNat (6*m)
        let seed:=phaseSpliceView (0:Fin 28) ready
        let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
        let rPaid:=((Bc-2)-H).toNat+1+1
        let readyPaid:=pPaid+3*m+(4*m+2+4*m+1)+rPaid
        let y:=run prep.ready seed readyPaid
        TexOriginalMeasuredWriteBank prep.ready seed readyPaid y ownsA ownsB ∧ y.state=27 ∧
        y.headA=A1+Int.ofNat (K*m) ∧ y.headB=H ∧
        y.tapeB=overwrite ready.tapeB ALo (F.put (ready.tapeB ALo) true) ∧
        (∀ i<m,let w:=y.tapeA (A1+Int.ofNat (K*m)+Int.ofNat i);rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧
          rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)) ∧
        (∀ i≤4*m,texEpochSlotOneWindowCap (y.tapeA (A1+Int.ofNat (K*m)+Int.ofNat i))=decide (i=4*m)) ∧
        (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (ready.tapeA z)) ∧
        (∀ z,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (ready.tapeA z) j) ∧
        (∀ z,(∀ i≤4*m,z≠A1+Int.ofNat (K*m)+Int.ofNat i) → y.tapeA z=ready.tapeA z) ∧
        readyPaid≤(2*(k+10)+16)*m ∧
        (∀ i<scale,let w:=y.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=scale)) ∧
        texSlotCounterValue scale (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=1 ∧
        let decisionSeed:=phaseSpliceView (0:Fin 20) y
        let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+scale
        let decisionPaid:=1+d+rPaid
        let z:=run prep.decision decisionSeed decisionPaid
        (∀ t<decisionPaid,(run prep.decision decisionSeed t).state≠(15:Fin 20)∧(run prep.decision decisionSeed t).state≠(19:Fin 20)) ∧
        z.state=(if 1+1=2^scale then (19:Fin 20) else 15) ∧
        z.headA=A1+Int.ofNat (K*m) ∧ z.headB=H ∧ z.tapeA=y.tapeA ∧ z.tapeB=y.tapeB ∧
        (∀ t≤decisionPaid,ownsA (run prep.decision decisionSeed t).headA∧ownsB (run prep.decision decisionSeed t).headB) ∧
        1<2^scale ∧ decisionPaid≤(2*(k+10)+3)*m) :=by
  intro L e m Dp W Bc B0 scale _N ALo F binding initialLow rightTag cueMarks cueValue mounted
  have actual:=texActualSelectedFirstCuePacketMountedReadyInletWithCounterMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
    ownsA ownsB writesA writesB pack positive Kroom rfl binding initialLow rightTag cueMarks cueValue mounted
  obtain ⟨cost,fields⟩:=actual
  refine ⟨cost,?_⟩
  intro paid ready
  obtain ⟨costReceipt,shortB,slotChart,wall,right,zero,marks,value⟩:=fields
  refine ⟨costReceipt,shortB,slotChart,wall,right,zero,marks,value,?_⟩
  have rectA : ∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z:=by
    have inputA:=pack.inputCue.2.2.2.2.2.2.2.2.2.2.2.1
    change ∀ z,pack.reset.headA≤z → z<pack.reset.headA+Int.ofNat (K*L) → ownsA z∧writesA z at inputA
    rw [pack.resetA] at inputA
    exact inputA
  have rectB : ∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z:=pack.inputCue.2.2.2.2.2.2.2.2.2.2.2.2
  have atA:ready.headA=A1+Int.ofNat (K*m):=costReceipt.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have atB0:ready.headB=Bp+Int.ofNat s+Int.ofNat (4*L+1+m):=costReceipt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have atB:ready.headB=W+Int.ofNat m:=by
    rw [atB0]
    change Bp+Int.ofNat s+Int.ofNat (4*L+1+m)=Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat m
    rw [show Int.ofNat (4*L+1+m)=Int.ofNat (4*L+1)+Int.ofNat m from (Int.ofNat_add_ofNat _ _).symm]
    omega
  exact texActualSelectedFirstCounterReadyThenDecisionAtReachedMaterial hk hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler
    ready s K positive Kroom A1 Bp ownsA ownsB writesA writesB atA atB shortB slotChart wall right zero marks value rectA rectB

end TwoTapes.Physical.Preparation
