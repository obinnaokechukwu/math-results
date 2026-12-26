module
public import WindowTexActualSelectedFirstCuePacketAllLaneInvariantMaterial
public import WindowTexActualSelectedAllLanePhysicalTableMaterial
public import WindowTexActualFixedLanePrefixMeasuredMaterial
public import WindowTexActualInitialLaneNormalizeMovingStepChartsMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexActualSelectedFirstCuePacketMountedAllLaneMovingReceiptMaterial
public import WindowTexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial
public import WindowTexActualSelectedFirstCuePacketRawRightChartMaterial
public import WindowTexActualSelectedFirstMovingReadyPhysicalChartsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- A genuine chosen mounted single physical all-lane receipt
gives the actual first moving ready inlet. Keep the one lane-cost
witness and all original measured Work, actual state/head/tape and
semantic fields. Derive the literal physical chart for ready28 on
that exact attained configuration; do not execute the next bank. -/
theorem texActualSelectedFirstCuePacketMountedReadyInletMaterial {q a b p h k g u v : Nat}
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
    (epochStart price row s K blocks : Nat) (A1 Bp : Int)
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
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB)
    (positive : 0<s) (Kroom : 8≤K) (blocksEq : blocks=k+10) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let scale:=texShortScale s
    let _N:=2^scale-2
    TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E
      pack.reset pack.cue s blocks Bp →
    (∀ j<2^scale,∀ t<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (pack.cue.tapeA (A1+Int.ofNat (j*(K*m)+t)))))=decide (t=0)) →
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 →
    TexActualSelectedFirstCuePacketMountedAllLaneMovingReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack →
    ∃ cost : Fin k→Nat,
      let paid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
      let ready:=run S pack.cue paid
      TexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
        S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
        ownsA ownsB writesA writesB pack cost ∧
      (∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (ready.tapeB (B0+Int.ofNat i))
        rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m)) ∧
      (∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
        (ready.tapeA (A1+Int.ofNat (K*m)+Int.ofNat i))))=decide (i=0)) ∧
      (∀ z,W+Int.ofNat m≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (ready.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))) ∧
      (∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 →
        decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (ready.tapeB z)=(1:Fin 2))=decide (z=Bc-1)) ∧
      (∀ l : Fin k,∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (ready.tapeB z) l.castSucc=false) :=by
  intro L e m Dp W Bc B0 scale _N binding initialLow rightTag mounted
  obtain ⟨cost,fields⟩:=mounted
  refine ⟨cost,?_⟩
  intro paid ready
  have actualCost : TexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack cost:=fields
  refine ⟨actualCost,?_⟩
  obtain ⟨_,_,_,finalInv,finalMoving,finalRaw,aEcho,bEcho,_,_,_,readyA,readyB,_,_,_,_⟩:=fields
  let x:=phaseSpliceView (texActualR6LaneEntryMaterial k) pack.cue
  let order:=texActualSelectedAllLaneOrderMaterial D hg hp ha hA hd hh hr E
  let comps:=fun (l : Fin k) neg=>texActualSelectedAllLaneComponentsMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E l filler neg
  let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
  let prefixBank:=texActualSelectedDistinctHighAllLanePrefixTableMaterial hk order (fun l=>comps l false) (fun l=>comps l true) back
  let prefixOut:=run prefixBank (texActualFixedLanePrefixSeedMaterial x (k-1)) (texActualLaneClockMaterial cost (k-1+1))
  have navHeld : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (prefixOut.tapeA z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (pack.cue.tapeA z):=finalMoving.1
  have rightChart:=texActualSelectedFirstCuePacketRawRightChartMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler S P
    source coins epochStart price row s K blocks positive Kroom blocksEq A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode
    ownsA ownsB writesA writesB pack binding rightTag
  have up : 0<scale:=by change 0<min s (2+s.log2/5); exact Nat.lt_min.mpr ⟨positive,by omega⟩
  have slotRoom : 2≤2^scale:=by
    have h:=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤scale from up)
    simpa only [Nat.pow_one] using h
  exact texActualSelectedFirstMovingReadyPhysicalChartsMaterial hp hN hw ha hA h0 hc hb hB hd hh hr D hg
    A1 W Bc B0 m K (2^scale) (Nat.two_pow_pos e) Kroom slotRoom pack.cue.tapeA prefixOut.tapeA ready.tapeA
    pack.cue.tapeB prefixOut.tapeB ready.tapeB (readyA.trans aEcho) (readyB.trans bEcho) navHeld initialLow
    finalInv.bShort finalInv.wHigh finalMoving.2.2.1 finalRaw rightChart

end TwoTapes.Physical.Preparation
