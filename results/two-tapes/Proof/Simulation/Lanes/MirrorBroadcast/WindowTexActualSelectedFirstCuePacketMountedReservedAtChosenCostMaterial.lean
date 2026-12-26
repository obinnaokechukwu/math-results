module
public import WindowTexActualSelectedFirstCuePacketAllLaneMovingReservedMeasuredMaterial
public import WindowTexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial
public import WindowTexActualSelectedFirstCuePacketAllLaneInvariantMaterial
public import WindowTexActualSelectedEnlargedAllLaneGrantsMaterial
public import WindowTexActualSelectedInitialAllLaneMovingRawControlMeasuredMaterial
public import WindowTexActualInitialLaneNormalizeMovingStepChartsMaterial
public import WindowTexActualSelectedInitialAllLaneMovingRawControlReservedGuideMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- True reserved wall chart at the actual already mounted chosen cost. The independently certified local reserved guide run is aligned by first-stop uniqueness on exactly the same table, seed and stop. No second global witness or execution assumption. -/
theorem texActualSelectedFirstCuePacketMountedReservedAtChosenCostMaterial {q a b p h k g u v : Nat}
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
    (epochStart price row s K blocks : Nat) (positive : 0<s) (Kroom : 8≤K) (blocksEq : blocks=k+10) (A1 Bp : Int)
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
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let _B0:=Dp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let _qAt:=fun l : Fin k=>(Int.ofNat (2*L)+pack.logicalOut.head l-logical.head l).toNat
    (∀ w l,marked w l=texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E l w) →
    TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E
      pack.reset pack.cue s blocks Bp →
    (∀ i≤4*L,texEpochRecordLeftRead hg (pack.cue.tapeB (Dp+Int.ofNat i))=decide (i=0) ∧
      texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) (pack.cue.tapeB (Dp+Int.ofNat i))=
        (if i=4*L then (1:Fin 2) else 0)) →
    (∀ j : Fin (k+1),texEpochLaneGuideRead D hg (pack.cue.tapeB (Bc-2)) j=decide (j=Fin.last k)) →

    ∀ cost : Fin k→Nat,
    TexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack cost →
    let paid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
    let out:=run S pack.cue paid
    ∀ z,W+Int.ofNat (6*m)≤z → z≤W+Int.ofNat (8*m) →
      texEpochLaneGuideRead D hg (out.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)) :=by
  intro L e m Dp W Bc B0 qAt markedFactor binding dChart mirrorGuides cost receipt paid out
  obtain ⟨otherCost,other⟩:=
    texActualSelectedFirstCuePacketAllLaneMovingReservedMeasuredMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
      S P source coins epochStart price row s K blocks positive Kroom blocksEq A1 Bp start logical ordinal cursor read marked recordLeft
      returned cueMode ownsA ownsB writesA writesB pack markedFactor binding dChart mirrorGuides
  unfold TexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial at receipt
  let otherPaid:=texActualLaneClockMaterial otherCost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
  let T:=texActualSelectedAllLanePhysicalTableMaterial hk ha0 hN hw ha hA hp hb hB hd hh hr D hg E filler
  let localSeed:=phaseSpliceView (texActualR6LaneEntryMaterial k) pack.cue
  let seed:=phaseSpliceOldCfg 10 (texActualFixedLanePrefixSeedMaterial localSeed (k-1))
  let stop : Fin (texActualR6OneLaneCountMaterial k*(k-1+1)+10):=⟨texActualR6OneLaneCountMaterial k*(k-1+1)+10-1,by omega⟩
  have first : TexEpochMeasuredBankCut T seed paid stop ownsA ownsB:=receipt.2.1
  have second : TexEpochMeasuredBankCut T seed otherPaid stop ownsA ownsB:=other.2.1
  have sameTime : otherPaid=paid:=by
    rcases lt_trichotomy otherPaid paid with h|h|h
    · exact False.elim (first.first otherPaid h second.hit)
    · exact h
    · exact False.elim (second.first paid h first.hit)
  have wall : ∀ z,W+Int.ofNat (6*m)≤z → z≤W+Int.ofNat (8*m) →
      texEpochLaneGuideRead D hg ((run T seed otherPaid).tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)):=
    other.2.2.2.2.2.2.2.2.2.2
  have echo : out.tapeB=(run T seed paid).tapeB:=receipt.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [sameTime] at wall
  intro z lo hi
  rw [echo]
  exact wall z lo hi

end TwoTapes.Physical.Preparation
