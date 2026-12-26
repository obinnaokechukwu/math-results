module
public import WindowTexOriginalActualAllSuccessfulShiftTable
public import WindowTexActualMovingDetectorFitARowCustodyMaterial
public import WindowTexActualMovingStageObserversMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Isolated actual emit row, arbitrary observed A field held by
the native selected incoming put. No reduction of the concrete
deep A navigation alphabet is needed in this row proof. -/
theorem texActualMovingShiftEmitARowObserverMaterial {p h b k g r:Nat}{V:Type}
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g)(lane:Fin k)
    (high:Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (obs:Fin (2*TexOriginalDirectDonorA p h)→V)
    (putHeld:∀ (w:Fin (2*TexOriginalDirectDonorA p h))(v:Fin g×Bool),
      obs (texEpochIncomingSlotPut hp E lane w v)=obs w):
    TexActualARowObserverMaterial (texOriginalActualWindowShiftEmitRows hp hd hh hr hg E lane high) obs:=by
  intro q x y
  unfold texOriginalActualWindowShiftEmitRows
  split
  · dsimp only
    by_cases v:(texEpochIncomingSlotDatum hp E x lane).2=true
    · rw [ite_eq_left v]
      exact putHeld _ _
    · rw [ite_eq_right v]
  · rfl

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual 73-mode shift uses only an outer temporary cap
or the selected incoming tuple writer on A. Both preserve the
entire recorded navigation word, hence in particular the selected
original deepest permanent/guide product. -/
theorem texActualMovingSuccessfulShiftLaneARowCustodyMaterial {p a b k g r:Nat}
    (hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)(lane:Fin k)
    (slotLow shortHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool):
    TexActualARowObserverMaterial (texOriginalActualSuccessfulShiftLaneTable hp hd hh hr hg D E lane slotLow shortHigh parentRight highB lowB)
      (texActualMovingStageNavReadMaterial hN hw ha hA hp):=by
  let obs:=texActualMovingStageNavReadMaterial hN hw ha hA hp
  have putHeld(w:Fin (TexActualSuccessShiftA p a))(v:Fin g×Bool):obs (texEpochIncomingSlotPut hp E lane w v)=obs w:=
    (texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (texEpochIncomingSlotPutFields hp E lane w v).1).2.1
  have capHeld(w:Fin (TexActualSuccessShiftA p a))(v:Bool):obs (texEpochSlotOneWindowCapPut w v)=obs w:=by
    unfold obs texActualMovingStageNavReadMaterial
    rw [(texEpochSlotOneWindowCapPutFields w v).2]
  have pair:TexActualARowObserverMaterial (texEpochSlotOneWindowCapClearPair (p:=p) (a:=a) highB lowB) obs:=by
    unfold texEpochSlotOneWindowCapClearPair
    apply texActualARowObserverSpliceMaterial
    · intro q x y
      unfold texSlotNavPaintPassTable
      split
      · exact capHeld x false
      · rfl
    · intro q x y
      unfold rulerSwapTable signedRulerDriveTable
      repeat' first | rfl | split
  have pairs(n:Nat):TexActualARowObserverMaterial (texEpochSlotOneWindowCapClearPairs (p:=p) (a:=a) highB lowB n) obs:=by
    induction n with
    | zero => exact pair
    | succ n ih =>
      rw [texEpochSlotOneWindowCapClearPairs]
      exact texActualARowObserverSpliceMaterial _ _ _ _ obs ih pair
  have suffixHeld : TexActualARowObserverMaterial (texOriginalActualShiftStageSuffixTable hp hd hh hr hg E lane
      (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))) obs:=by
    unfold texOriginalActualShiftStageSuffixTable
    let wall:=fun w:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>texEpochLaneGuideRead D hg w (Fin.last k)
    let retain:=texActualSuccessShiftRetainBranchRows (a:=a) hp hd hh hr hg E lane wall
    let seek:=texOriginalActualSavedLeftSeekRows (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) hg
    let empty:=phaseSpliceTable retain seek (1:Fin 3) (0:Fin 2)
    let both:=phaseSpliceTable empty seek (phaseSpliceOldMode 2 (2:Fin 3)) (0:Fin 2)
    let append:=texOriginalShiftAppendSavedTable (a:=a) hp hd hh hr E lane hg false (texEpochSlotOneWindowCap (p:=p) (a:=a))
    have retainHeld:TexActualARowObserverMaterial retain obs:=by
      intro q x y
      unfold retain texActualSuccessShiftRetainBranchRows
      split
      · exact putHeld _ _
      · rfl
    have seekHeld:TexActualARowObserverMaterial seek obs:=by
      intro q x y
      unfold seek texOriginalActualSavedLeftSeekRows
      repeat' first | rfl | split
    have appendHeld:TexActualARowObserverMaterial append obs:=by
      intro q x y
      unfold append texOriginalShiftAppendSavedTable
      split
      · exact putHeld _ _
      · rfl
    have emptyHeld:TexActualARowObserverMaterial empty obs:=
      texActualARowObserverSpliceMaterial retain seek _ _ obs retainHeld seekHeld
    have bothHeld:TexActualARowObserverMaterial both obs:=
      texActualARowObserverSpliceMaterial empty seek _ _ obs emptyHeld seekHeld
    exact texActualARowObserverSpliceMaterial both append _ _ obs bothHeld appendHeld
  let clear:=texEpochClearSelectedStationaryGuideTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg lane
  let emit:=texOriginalActualWindowShiftEmitRows hp hd hh hr hg E lane shortHigh
  let cue:=texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg lane true
  let seek:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) parentRight
  let back:=texActualSuccessShiftLeaveBLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
  let cross:=texActualSuccessShiftLeaveARight (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
  let inlet:=phaseSpliceTable (phaseSpliceTable seek back (1:Fin 2) (0:Fin 2)) cross (3:Fin 4) (0:Fin 2)
  let paint:=texEpochSlotOneWindowCapClearPairs (p:=p) (a:=a) highB lowB 5
  let stamp:=texEpochSlotOneFinalWindowCapTable (p:=p) (a:=a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
  let first:=phaseSpliceTable paint stamp (23:Fin 24) (0:Fin 2)
  let seekLow:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false
  let seekHigh:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) shortHigh .right .stay false
  let near:=phaseSpliceTable (phaseSpliceTable seekLow seekHigh (1:Fin 2) (0:Fin 2)) cross (3:Fin 4) (0:Fin 2)
  let author:=phaseSpliceTable (phaseSpliceTable first near (25:Fin 26) (0:Fin 6)) stamp (31:Fin 32) (0:Fin 2)
  let mark:=fun w:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>texEpochLaneGuideRead D hg w lane.castSucc
  let cueReturn:=phaseSpliceTable
    (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) mark)
    (texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg lane false) (1:Fin 2) (0:Fin 2)
  let wall:=fun w:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>texEpochLaneGuideRead D hg w (Fin.last k)
  let suffix:=texOriginalActualShiftStageSuffixTable (a:=a) hp hd hh hr hg E lane wall
  let stageCross:=texOriginalActualStageLeaveFar (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
  let stageSeek:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    (texEpochSlotOneWindowCap (p:=p) (a:=a)) .left .stay false
  let erase:=texOriginalActualStageNearErase (p:=p) (a:=a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
  let stageReturn:=phaseSpliceTable (phaseSpliceTable stageCross stageSeek (1:Fin 2) (0:Fin 2)) erase (3:Fin 4) (0:Fin 2)
  let windowReturn:=phaseSpliceTable
    (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) wall)
    (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) (texEpochRecordLeftRead hg))
    (1:Fin 2) (0:Fin 2)
  let prepare:=phaseSpliceTable stageReturn windowReturn (5:Fin 6) (0:Fin 4)
  let deposit:=texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg false
  let write:=phaseSpliceTable prepare deposit (9:Fin 10) (0:Fin 2)
  let final:=phaseSpliceTable write seekLow (11:Fin 12) (0:Fin 2)
  let a4:=phaseSpliceTable clear emit (1:Fin 2) (0:Fin 2)
  let a6:=phaseSpliceTable a4 cue (3:Fin 4) (0:Fin 2)
  let a12:=phaseSpliceTable a6 inlet (5:Fin 6) (0:Fin 6)
  let middle:=phaseSpliceTable author cueReturn (33:Fin 34) (0:Fin 4)
  let tail:=texOriginalActualFitStickySplice suffix final (4:Fin 9) (8:Fin 9) (0:Fin 14) (0:Fin 14)
  let a50:=phaseSpliceTable a12 middle (11:Fin 12) (0:Fin 38)

  have clearHeld:TexActualARowObserverMaterial clear obs:=by
    intro q x y
    unfold clear texEpochClearSelectedStationaryGuideTable
    split <;> rfl
  have emitHeld:TexActualARowObserverMaterial emit obs:=
    texActualMovingShiftEmitARowObserverMaterial hp hd hh hr hg E lane shortHigh obs putHeld
  have cueHeld:TexActualARowObserverMaterial cue obs:=by
    intro q x y
    unfold cue texOriginalActualShiftRetainedCueRows
    split <;> rfl
  have seekHeld:TexActualARowObserverMaterial seek obs:=by
    intro q x y
    unfold seek texOriginalActualShiftChildRightSeek
    repeat' first | rfl | split
  have backHeld:TexActualARowObserverMaterial back obs:=by
    intro q x y
    unfold back texActualSuccessShiftLeaveBLeft
    split <;> rfl
  have crossHeld:TexActualARowObserverMaterial cross obs:=by
    intro q x y
    unfold cross texActualSuccessShiftLeaveARight
    split <;> rfl
  have inletHeld:TexActualARowObserverMaterial inlet obs:=
    texActualARowObserverSpliceMaterial _ cross _ _ obs
      (texActualARowObserverSpliceMaterial seek back _ _ obs seekHeld backHeld) crossHeld
  have paintHeld:TexActualARowObserverMaterial paint obs:=pairs _
  have stampHeld:TexActualARowObserverMaterial stamp obs:=by
    intro q x y
    unfold stamp texEpochSlotOneFinalWindowCapTable
    split
    · exact capHeld _ _
    · rfl
  have firstHeld:TexActualARowObserverMaterial first obs:=
    texActualARowObserverSpliceMaterial paint stamp _ _ obs paintHeld stampHeld
  have lowHeld:TexActualARowObserverMaterial seekLow obs:=texActualMovingARulerObserverMaterial _ _ _ _ obs
  have highHeld:TexActualARowObserverMaterial seekHigh obs:=texActualMovingARulerObserverMaterial _ _ _ _ obs
  have nearHeld:TexActualARowObserverMaterial near obs:=
    texActualARowObserverSpliceMaterial _ cross _ _ obs
      (texActualARowObserverSpliceMaterial seekLow seekHigh _ _ obs lowHeld highHeld) crossHeld
  have authorHeld:TexActualARowObserverMaterial author obs:=
    texActualARowObserverSpliceMaterial _ stamp _ _ obs
      (texActualARowObserverSpliceMaterial first near _ _ obs firstHeld nearHeld) stampHeld
  have cueReturnHeld:TexActualARowObserverMaterial cueReturn obs:=by
    unfold cueReturn
    apply texActualARowObserverSpliceMaterial
    · exact texActualMovingASeekObserverMaterial _ _ _ _ obs
    · intro q x y
      unfold texOriginalActualShiftRetainedCueRows
      split <;> rfl
  have stageCrossHeld:TexActualARowObserverMaterial stageCross obs:=by
    intro q x y
    unfold stageCross texOriginalActualStageLeaveFar
    split <;> rfl
  have stageSeekHeld:TexActualARowObserverMaterial stageSeek obs:=texActualMovingARulerObserverMaterial _ _ _ _ obs
  have eraseHeld:TexActualARowObserverMaterial erase obs:=by
    intro q x y
    unfold erase texOriginalActualStageNearErase
    split
    · exact capHeld _ _
    · rfl
  have stageReturnHeld:TexActualARowObserverMaterial stageReturn obs:=
    texActualARowObserverSpliceMaterial _ erase _ _ obs
      (texActualARowObserverSpliceMaterial stageCross stageSeek _ _ obs stageCrossHeld stageSeekHeld) eraseHeld
  have windowReturnHeld:TexActualARowObserverMaterial windowReturn obs:=by
    unfold windowReturn
    apply texActualARowObserverSpliceMaterial
    · exact texActualMovingASeekObserverMaterial _ _ _ _ obs
    · exact texActualMovingASeekObserverMaterial _ _ _ _ obs
  have prepareHeld:TexActualARowObserverMaterial prepare obs:=
    texActualARowObserverSpliceMaterial stageReturn windowReturn _ _ obs stageReturnHeld windowReturnHeld
  have depositHeld:TexActualARowObserverMaterial deposit obs:=by
    intro q x y
    unfold deposit texEpochInitialWindowDepositSignedTable
    split <;> rfl
  have writeHeld:TexActualARowObserverMaterial write obs:=
    texActualARowObserverSpliceMaterial prepare deposit _ _ obs prepareHeld depositHeld
  have finalHeld:TexActualARowObserverMaterial final obs:=
    texActualARowObserverSpliceMaterial write seekLow _ _ obs writeHeld lowHeld
  have a4Held:TexActualARowObserverMaterial a4 obs:=
    texActualARowObserverSpliceMaterial clear emit _ _ obs clearHeld emitHeld
  have a6Held:TexActualARowObserverMaterial a6 obs:=
    texActualARowObserverSpliceMaterial a4 cue _ _ obs a4Held cueHeld
  have a12Held:TexActualARowObserverMaterial a12 obs:=
    texActualARowObserverSpliceMaterial a6 inlet _ _ obs a6Held inletHeld
  have middleHeld:TexActualARowObserverMaterial middle obs:=
    texActualARowObserverSpliceMaterial author cueReturn _ _ obs authorHeld cueReturnHeld
  have tailHeld:TexActualARowObserverMaterial tail obs:=
    texActualMovingARowObserverStickySpliceMaterial suffix final _ _ _ _ obs suffixHeld finalHeld
  have a50Held:TexActualARowObserverMaterial a50 obs:=
    texActualARowObserverSpliceMaterial a12 middle _ _ obs a12Held middleHeld
  rw [texActualSuccessfulShiftLaneTableGroupingMaterial]
  change TexActualARowObserverMaterial (phaseSpliceTable a50 tail (49:Fin 50) (0:Fin 23)) obs
  exact texActualARowObserverSpliceMaterial a50 tail _ _ obs a50Held tailHeld

theorem texActualMovingAllSuccessfulShiftARowCustodyMaterial {p a b k g r:Nat} (hk:0<k)
    (hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r)(E:Fin p≃TexOriginalLogicalRecord k g)
    (slotLow shortHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool):
    TexActualARowObserverMaterial (texOriginalActualAllSuccessfulShiftTable hk hp hd hh hr hg D E slotLow shortHigh parentRight highB lowB)
      (texActualMovingStageNavReadMaterial hN hw ha hA hp):=by
  unfold texOriginalActualAllSuccessfulShiftTable
  apply texActualARowObserverFixedPrefixMaterial
  intro lane
  exact texActualMovingSuccessfulShiftLaneARowCustodyMaterial hN hw ha hA hp hd hh hr hg D E lane slotLow shortHigh parentRight highB lowB

end TwoTapes.Physical.Preparation
