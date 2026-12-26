module
public import WindowTexActualInitialLaneGuideReadOnlyObserverRowsMaterial
public import WindowTexActualSuccessShiftFullWordDepositMaterial
public import WindowTexActualSelectedInitialLaneOrderBroadcastObserverRowsMaterial
public import WindowTexActualSelectedInitialLaneReflectObserverRowsMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualLateProjectedRowRunCustodyMaterial
public import WindowTexActualMeasuredMountedPrefixObserverJoinMaterial
public import WindowTexActualSelectedEnlargedGuidedCueOnlyParentPacketMaterial
public import WindowTexActualR6EpochSentinelCueOnlyAllLanePhysicalReplayProperMaterialAndNoZero
public import WindowTexActualSelectedAllLanePhysicalFirstComparatorRowsMaterial
public import WindowTexActualR6CueOnlyAllLaneRetagModeAndPoseMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected incoming24, clear6 and trailing28 physical
rows retain the same original navigation and independent raw B
observation. The actual selected A tuple put is certified by the
native incoming protected field, and the actual W deposit
preserves the physical raw-control tuple. Other positioning and
guide writes use the already verified literal row owners. -/
theorem texActualSelectedInitialLaneIncomingTrailingObserverRowsMaterial {p a b k g r:Nat}{alpha beta:Type}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (D:(Fin (k+1) → Bool)≃Fin r) (hg:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k) (filler:Fin g) (reverse:Bool)
    (Aobs:Fin (TexActualSuccessShiftA p a) → alpha) (Bobs:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → beta)
    (aFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → Aobs x=Aobs y)
    (rawFactor:∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y → Bobs x=Bobs y)
    (bFactor:∀ x y,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) y) → Bobs x=Bobs y) :
    TexActualSelectedPhysicalObserverRowsMaterial (texActualSelectedIncoming24TableMaterial hN hw ha hA hp hd hh hr E lane hg filler reverse) Aobs Bobs ∧
    TexActualSelectedPhysicalObserverRowsMaterial (texActualSelectedClearStationaryAndReturnA1TableMaterial h0 hN hw ha hA hp D hg lane) Aobs Bobs ∧
    TexActualSelectedPhysicalObserverRowsMaterial (texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse) Aobs Bobs :=by
  let A:=TexActualSuccessShiftA p a
  let B:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b
  let held {n:Nat}(T:Table n A B):Prop:=TexActualSelectedPhysicalObserverRowsMaterial T Aobs Bobs
  let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let high:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let origin:=texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp
  let recordEnd:=fun w:Fin (TexOriginalSharedFrameB p b)=>decide
    (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w)))=(1:Fin 2))
  let pref:=texEpochIncomingTemplatePrefix (h:=TexActualDetectorDeepRawA a) hp E lane
  let sentinel:=texEpochIncomingTemplateStop (h:=TexActualDetectorDeepRawA a) hp
  let mark:=texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
  have splice {n m:Nat}(X:Table n A B)(Y:Table m A B)(gate:Fin n)(launch:Fin m)(x:held X)(y:held Y):
      held (phaseSpliceTable X Y gate launch):=
    texActualLateBranchSpliceWriteCustodyMaterial X Y gate launch Aobs Bobs x y
  obtain ⟨_,_,rewind,_,_,_,_,_,clear,markTrail,toW,_,rightSeek,pairs⟩:=
    texActualInitialLaneGuideReadOnlyObserverRowsMaterial D hg lane reverse (decide (lane.val+1=k)) lo hi high origin recordEnd Aobs Bobs rawFactor
  have drive (sel:Fin A→Bool)(ma mb:Motion)(last:Bool):held (signedRulerDriveTable sel ma mb last):=by
    intro q x y
    unfold signedRulerDriveTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have putA (x:Fin A)(v:Fin g×Bool):Aobs (texEpochIncomingSlotPut hp E lane x v)=Aobs x:=
    aFactor _ _ (texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _
      (texEpochIncomingSlotPutFields (h:=TexActualDetectorDeepRawA a) hp E lane x v).1).2.1
  have assign:held (texEpochAssignIncomingLaneTable hp hd hh hr E lane hg pref hi filler reverse):=by
    intro q x y
    unfold texEpochAssignIncomingLaneTable
    split
    · exact ⟨putA _ _,rfl⟩
    · exact ⟨rfl,rfl⟩
  have cohort:held (texEpochIncomingCohortTable hp hd hh hr E lane hg pref hi high sentinel filler reverse):=by
    intro q x y
    unfold texEpochIncomingCohortTable
    split
    · exact ⟨rfl,rfl⟩
    · exact assign 0 x y
    · exact drive high .right .stay false 0 x y
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have fresh:held (texEpochFreshDistributionStartTable sentinel pref lo hi reverse):=by
    unfold texEpochFreshDistributionStartTable texEpochFreshSourceOffsetTable
    apply splice
    · intro q x y
      unfold texEpochFreshDistributionChoiceTable
      split <;> exact ⟨rfl,rfl⟩
    · exact splice _ _ _ _ (pairs _ 2) (drive _ _ _ _)
  have incoming:held (texActualSelectedIncoming24TableMaterial hN hw ha hA hp hd hh hr E lane hg filler reverse):=by
    unfold texActualSelectedIncoming24TableMaterial
    exact texActualEitherTerminalObserverRowsMaterial _ _ _ _ _ Aobs Bobs
      (splice _ _ _ _ (rightSeek mark) fresh) cohort
  have cleared:held (texActualSelectedClearStationaryAndReturnA1TableMaterial h0 hN hw ha hA hp D hg lane):=by
    unfold texActualSelectedClearStationaryAndReturnA1TableMaterial
    exact splice _ _ _ _ (splice _ _ _ _ (rightSeek _) clear) rewind
  have capture:held (texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg reverse (texEpochSlotOneWindowCap (p:=p) (a:=a))):=by
    intro q x y
    unfold texActualDetectorSignedCaptureTable
    split
    · exact ⟨putA _ _,rfl⟩
    · exact ⟨rfl,rfl⟩
  have deposit:held (texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg false):=by
    intro q x y
    unfold texEpochInitialWindowDepositSignedTable
    split
    · exact ⟨rfl,bFactor _ _ (texEpochInitialWindowDepositWordFields hp hd hh hr E lane hg y _).2.1⟩
    · exact ⟨rfl,rfl⟩
  have stage:held (texActualSelectedInitialWindowStageTableMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse):=by
    unfold texActualSelectedInitialWindowStageTableMaterial
    exact splice _ _ _ _ (splice _ _ _ _ (splice _ _ _ _ (splice _ _ _ _ capture rewind) toW) deposit) rewind
  have trailing:held (texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse):=by
    unfold texActualSelectedTrailingAndInitialWindowTableMaterial
    exact splice _ _ _ _ (splice _ _ _ _ (splice _ _ _ _ (rightSeek mark) (pairs _ 2)) markTrail) stage
  exact ⟨incoming,cleared,trailing⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual enlarged fixed all-lane bank, including its final
literal ten-mode launch, retains the original navigation and
independently factored raw B control on every finite row.
Each constituent field law is native exact and the factory
selects the same logical k and same physical carrier. -/
theorem texActualSelectedInitialAllLaneOriginalObserverRowsMaterial {p a b k g r:Nat}{alpha beta:Type}
    (hk:0<k) (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G:(Fin (k+1) → Bool)≃Fin r) (hg:0<r) (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin g)
    (Aobs:Fin (TexActualSuccessShiftA p a) → alpha)
    (Bobs:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b) → beta)
    (aFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → Aobs x=Aobs y)
    (rawFactor:∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y → Bobs x=Bobs y)
    (bFactor:∀ x y,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) y) → Bobs x=Bobs y) :
    TexActualSelectedPhysicalObserverRowsMaterial
      (texActualSelectedAllLanePhysicalTableMaterial hk h0 hN hw ha hA hp hb hB hd hh hr G hg E filler) Aobs Bobs :=by
  let A:=TexActualSuccessShiftA p a
  let B:=TexEpochRecordGuideSize r*TexFixedArithFullB p b
  let held {n:Nat}(T:Table n A B):Prop:=TexActualSelectedPhysicalObserverRowsMaterial T Aobs Bobs
  let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let nav:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let origin:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
  let hiB:=fun w=>rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
  let loB:=fun w=>rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
  let recordEnd:=fun w:Fin (TexFixedArithFullB p b)=>decide
    (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w)))=(1:Fin 2))
  let comps:=fun (i:Fin k) neg=>texActualSelectedAllLaneComponentsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E i filler neg
  let order:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E
  let back:=texEpochActualMirrorToStationaryLeftTable (a:=A) (b:=TexFixedArithFullB p b) hg
  let dHigh:=fun w:Fin B=>texEpochLaneGuideRead G hg w (Fin.last k)
  have castRows {n m:Nat}(eq:n=m)(T:Table n A B)(h:held T):
      held (cast (congrArg (fun z=>Table z A B) eq) T):=by subst m; exact h
  have compare (lane:Fin k):held (order lane):=
    texActualSelectedInitialLaneOrderObserverRowsMaterial hN hw ha hA hp hd hh hr G hg E lane Aobs Bobs aFactor
  have suffix (lane:Fin k)(neg:Bool):held (texActualSelectedDistinctHighLaneSuffixTableMaterial (comps lane neg) back):=by
    obtain ⟨reach,cleanup,rewind,sign,advance,high,backRows,_,_,_,_,_,_,_⟩:=
      texActualInitialLaneGuideReadOnlyObserverRowsMaterial G hg lane neg (decide (lane.val+1=k)) lo hi nav origin recordEnd Aobs Bobs rawFactor
    have reflected:=texActualSelectedInitialLaneReflectObserverRowsMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
      Aobs Bobs aFactor bFactor
    have broadcast:=texActualSelectedInitialLaneBroadcastObserverRowsMaterial h0 hN hw ha hA hp E lane
      (texActualSelectedBroadcastMirrorPrefixMaterial hg hp hd hh hr E lane) hiB loB Aobs Bobs aFactor
    obtain ⟨incoming,clear,stage⟩:=texActualSelectedInitialLaneIncomingTrailingObserverRowsMaterial h0 hN hw ha hA hp hd hh hr
      G hg E lane filler neg Aobs Bobs aFactor rawFactor bFactor
    have signCast:held (comps lane neg).sign:=by
      unfold comps texActualSelectedAllLaneComponentsMaterial
      exact castRows (show 19+k=6+(8+(k+2))+3 by omega) _ sign
    exact texActualDistinctHighLaneSuffixObserverRowsMaterial (comps lane neg) back Aobs Bobs
      reach reflected broadcast cleanup rewind signCast advance high incoming clear stage backRows
  have launch:held (texActualFirstMovingLaunch10TableMaterial dHigh lo hi nav):=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,last,_,_⟩:=
      texActualInitialLaneGuideReadOnlyObserverRowsMaterial G hg (⟨0,hk⟩:Fin k) false false lo hi nav origin recordEnd Aobs Bobs rawFactor
    exact last
  exact texActualSelectedAllLanePhysicalObserverFoldMaterial hk h0 hN hw ha hA hp hb hB hd hh hr G hg E filler Aobs Bobs
    compare suffix launch

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original permanent A and parent header are actually held
on every physical run prefix of the chosen complete logical k-lane
bank. This is a static finite table property instantiated to the
same original attained cue seed, not a second measured endpoint. -/
theorem texActualSelectedInitialAllLaneOriginalFieldsRunMaterial {p a b k g r:Nat}
    (hk:0<k) (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G:(Fin (k+1) → Bool)≃Fin r) (hg:0<r) (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin g)
    (T:Table (texActualR6OneLaneCountMaterial k*(k-1+1)+10)
      (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (same:T=texActualSelectedAllLanePhysicalTableMaterial hk h0 hN hw ha hA hp hb hB hd hh hr G hg E filler)
    (seed:Configuration (texActualR6OneLaneCountMaterial k*(k-1+1)+10)
      (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) :
    let Aobs:=fun w=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    let Bobs:=texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)
    ∀ t,(∀ z,Aobs ((run T seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      ∀ z,Bobs ((run T seed t).tapeB z)=Bobs (seed.tapeB z) :=by
  intro Aobs Bobs
  have chosen:=texActualSelectedInitialAllLaneOriginalObserverRowsMaterial hk h0 hN hw ha hA hp hb hB hd hh hr G hg E filler Aobs Bobs
    (fun _ _ eq=>congrArg (consumedPackedKeepB h0) eq)
    (texActualHeaderDigitRawFactorMaterial hd hr (texEpochRecordGuidePos hg))
    (texActualHeaderDigitMirrorControlFactorMaterial hp hd hh hr (texEpochRecordGuidePos hg))
  have rows:TexActualSelectedPhysicalObserverRowsMaterial T Aobs Bobs:=by rw [same]; exact chosen
  exact texActualLateProjectedRowRunCustodyMaterial T Aobs Bobs rows seed

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualSelectedCueOnlyAllLanePhysicalFieldsProperFromMeasuredCutMaterialAndNoZero
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}
    (hg : 0<h) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (mirrorCodec : (Fin (k+1) → Bool)≃Fin h)
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k)
    (allLanesShape : allLanes=k*(315+2*k)+10)
 :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let _oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
    let longLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let longHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortHi:=high
    let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr blocks longLo longHi shortLo shortHi
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let token:=fun w=>U.token (U.keepB w)
    ∀ (old : Table q A D)
      (restLater : Fin (texActualR6CoreExtraMaterial W) → Fin A → Fin D → Instruction (q+texActualR6CoreExtraMaterial W) A D)
      (movingEntry : Fin W.movingCopy)
      (T : TexActualEpochGlobalPhaseTablesMaterial A D opening closing)
      (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
      (blank : Fin g) (cue : Configuration Q A D) (paid:Nat),
    let hLane : 0<W.lanes:=kPos
    let hFirstWidth : 13≤W.epochAllLaneModes:=by change 13≤allLanes; rw [allLanesShape]; exact texActualFirstOrderAllLaneRoomMaterial k kPos
    let firstOrder:=texActualSelectedFirstOrderTableMaterial kPos mirrorCodec hg hp ha hA hd hh hr enc
    let allWidth : W.epochAllLaneModes=k*(315+2*k)+10:=allLanesShape
    let fallback:=texActualR6SelectedAllLanePhysicalRestMaterial W kPos allWidth ha0 hN hw ha hA hp hb hB hd hh hr mirrorCodec hg enc blank restLater
    let rest:=texActualR6FirstOrderPrefixSuffixMaterial W hFirstWidth firstOrder fallback
    let local79:=texActualFirstReturnSelectedCue79TableMaterial kPos mirrorCodec hg hp h0 hc hb hB hN hw ha hA hd hh hr enc
    let firstOrderEntry:=texActualR6FirstOrderEntryMaterial q W hFirstWidth
    let restDirect:=texActualR6Cue79ReturnDirectMaterial W hLane local79 (44:Fin 79) (78:Fin 79) firstOrderEntry rest
    let next:=texActualR6Cue79ReturnEmbedIndexMaterial W hLane 0
    let width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k :=rfl
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let ingressEntry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=p) (a:=a) ha0 hN hw ha hA hp
    let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=p) (b:=b) (g:=h) hb hp hB hd hr hg
    let loB:=fun w : Fin D=>rulerLowBit (bBits w)
    let hiB:=fun w : Fin D=>rulerHighBit (bBits w)
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let _highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let _originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let _edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let direct:=texActualR6FirstResetDirectMaterial W resetPut loB hiB lowA next restDirect
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let n:=texActualR6OneLaneCountMaterial k*(k-1+1)+10
    let bank:=texActualSelectedAllLanePhysicalTableMaterial kPos ha0 hN hw ha hA hp hb hB hd hh hr mirrorCodec hg enc blank
    let localSeed:=phaseSpliceView (texActualR6LaneEntryMaterial k) cue
    let seed:=phaseSpliceOldCfg 10 (texActualFixedLanePrefixSeedMaterial localSeed (k-1))
    let stop:Fin n:=⟨n-1,by omega⟩
    cue.state=lift firstOrderEntry →
    (∀t<paid,(run bank seed t).state≠stop) →
    let Aobs:=fun w:Fin A=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    let Bobs:=texActualHeaderDigitObserveMaterial hd hr gr
    (∀t≤paid,(∀z,Aobs ((run S cue t).tapeA z)=Aobs (cue.tapeA z)) ∧
      (∀z,Bobs ((run S cue t).tapeB z)=Bobs (cue.tapeB z)) ∧ (run S cue t).state≠returned) ∧
    (∀t<paid,(run S cue t).state≠zero) :=by
  intro ingress W E A D Q rawFull oldFull full allocatorStop home low high oldA gr highB H longLo longHi shortLo shortHi B raw base U token
    old restLater movingEntry T rootEntry blank cue paid hLane hFirstWidth firstOrder allWidth fallback rest local79 firstOrderEntry restDirect next width C ingressEntry suffix
    resetPut bBits loB hiB aBits lowA highA originA edgeA repaintStart direct core lift returned zero code prod live done S n bank localSeed seed stop atMode early Aobs Bobs
  have nWidth:n=k*(315+2*k)+10:=texActualSelectedDistinctHighAllLanePrefixWidthMaterial k kPos
  have nRoom:14≤n:=by
    have h:=Nat.mul_le_mul_right (315+2*k) kPos
    rw [Nat.one_mul] at h
    rw [nWidth]; omega
  have np:0<n:=by omega
  have room:n≤W.epochAllLaneModes:=by rw [nWidth,allWidth]
  let rRoom:0+n≤texActualR6CoreRangeWidthMaterial W 8:=by
    change 0+n≤W.epochAllLaneModes
    simpa only [Nat.zero_add] using room
  let retag:=fun i:Fin n=>lift (texActualR6MovingRangeSubRetagMaterial q W 8 0 rRoom
    (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) i)
  have seedFacts:=texActualCueOnlyAllLaneLocalSeedFieldsMaterial (texActualR6LaneEntryMaterial k) rfl cue (k-1) 10
  have modeFacts:=texActualR6CueOnlyAllLaneRetagModesMaterial W hFirstWidth rRoom (by omega : 1<n) stop rfl lift seed.state seedFacts.1
  have seedEq:texActualMovingRetagCfgMaterial retag seed=cue:=
    texActualRetagCfgOfFieldsMaterial retag seed cue (modeFacts.1.trans atMode.symm)
      seedFacts.2.1 seedFacts.2.2.1 seedFacts.2.2.2.1 seedFacts.2.2.2.2
  have ordinary (i:Fin 13)(h8:i≠8)(h10:i≠10)(h12:i≠12)(x:Fin A)(y:Fin D):
      let embed:=fun j:Fin 13=>(⟨j.val,by have h:=j.isLt; omega⟩:Fin n)
      let row:=firstOrder i x y
      bank (embed i) x y=⟨embed row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩:=
    texActualSelectedAllLanePhysicalFirstComparatorRowsMaterial kPos ha0 hN hw ha hA hp hb hB hd hh hr mirrorCodec hg enc blank i h8 h10 h12 x y
  have actual:=texActualR6EpochSentinelCueOnlyAllLanePhysicalReplayProperMaterialAndNoZero W gr hd hr old full allocatorStop oldA H B
    width C hFirstWidth firstOrder np room nRoom bank ordinary direct restLater repaintStart movingEntry token T rootEntry home low
    seed paid (fun t ht h=>early t ht (Fin.ext h))
  have localFields : ∀t,(∀z,Aobs ((run bank seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (∀z,Bobs ((run bank seed t).tapeB z)=Bobs (seed.tapeB z)) :=
    texActualSelectedInitialAllLaneOriginalFieldsRunMaterial kPos ha0 hN hw ha hA hp hb hB hd hh hr mirrorCodec hg enc blank bank rfl seed
  have replay : ∀t≤paid,run S cue (0+t)=
      ⟨retag (run bank seed t).state,(run bank seed t).tapeA,(run bank seed t).tapeB,
        (run bank seed t).headA,(run bank seed t).headB⟩:=by
    intro t ht
    have eq:run S (texActualMovingRetagCfgMaterial retag seed) t=texActualMovingRetagCfgMaterial retag (run bank seed t):=(actual.1 t ht).1
    rw [seedEq] at eq
    simpa only [Nat.zero_add,texActualMovingRetagCfgMaterial] using eq
  have aFields:=texActualMeasuredMountedPrefixObserverJoinMaterial S bank cue seed retag 0 paid
    (fun d z=>Aobs (d.tapeA z)) (fun d z=>Aobs (d.tapeA z)) (fun _=>True) replay
    (fun _ _=>rfl) (fun t ht z _=>by have h:=Nat.eq_zero_of_le_zero ht; subst t; rfl)
    (fun t _ z _=>(localFields t).1 z)
  have bFields:=texActualMeasuredMountedPrefixObserverJoinMaterial S bank cue seed retag 0 paid
    (fun d z=>Bobs (d.tapeB z)) (fun d z=>Bobs (d.tapeB z)) (fun _=>True) replay
    (fun _ _=>rfl) (fun t ht z _=>by have h:=Nat.eq_zero_of_le_zero ht; subst t; rfl)
    (fun t _ z _=>(localFields t).2 z)
  refine ⟨?_,?_⟩
  · intro t ht
    have safe:(run S (texActualMovingRetagCfgMaterial retag seed) t).state≠returned:=(actual.1 t ht).2
    rw [seedEq] at safe
    have bound:t≤0+paid:=by simpa only [Nat.zero_add] using ht
    exact ⟨fun z=>aFields t bound z trivial,fun z=>bFields t bound z trivial,safe⟩
  · intro t ht
    have safe:(run S (texActualMovingRetagCfgMaterial retag seed) t).state≠zero:=actual.2 t ht
    rw [seedEq] at safe
    exact safe

end TwoTapes.Physical.Preparation
