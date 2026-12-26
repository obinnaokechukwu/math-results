module
public import WindowTexActualR6ConcreteMovingPostBanksMaterial
public import WindowTexActualMovingARowObserverMaterial
public import WindowTexActualMovingReturnBRowObserverMaterial
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualConcreteCountdownNormalizedObserversMaterial
public import WindowTexActualDetectorAllFitTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def TexActualEndingPostRowCustodyMaterial {q a b:Nat}{U V:Type}
    (T:Table q a b) (Aobs:Fin a→U) (Bobs:Fin b→V):Prop:=
  TexActualARowObserverMaterial T Aobs ∧ TexActualBRowObserverMaterial T Bobs

theorem texActualEndingPostRowsSpliceMaterial {n m a b:Nat}{U V:Type}
    (T:Table n a b) (R:Table m a b) (stop:Fin n) (launch:Fin m) (Aobs:Fin a→U) (Bobs:Fin b→V)
    (first:TexActualEndingPostRowCustodyMaterial T Aobs Bobs) (next:TexActualEndingPostRowCustodyMaterial R Aobs Bobs):
    TexActualEndingPostRowCustodyMaterial (phaseSpliceTable T R stop launch) Aobs Bobs := by
  exact ⟨texActualARowObserverSpliceMaterial T R stop launch Aobs first.1 next.1,
   texActualBRowObserverSpliceMaterial T R stop launch Bobs first.2 next.2⟩

theorem texActualEndingPostRowsStickyMaterial {n m a b:Nat}{U V:Type}
    (T:Table n a b) (R:Table m a b) (fail pass:Fin n) (fl pl:Fin m) (Aobs:Fin a→U) (Bobs:Fin b→V)
    (first:TexActualEndingPostRowCustodyMaterial T Aobs Bobs) (next:TexActualEndingPostRowCustodyMaterial R Aobs Bobs):
    TexActualEndingPostRowCustodyMaterial (texOriginalActualFitStickySplice T R fail pass fl pl) Aobs Bobs := by
  constructor
  · intro q x y
    unfold texOriginalActualFitStickySplice
    split
    · dsimp only
      split
      · exact next.1 fl x y
      · split
        · exact next.1 pl x y
        · exact first.1 _ x y
    · exact next.1 _ x y
  · intro q x y
    unfold texOriginalActualFitStickySplice
    split
    · dsimp only
      split
      · exact next.2 fl x y
      · split
        · exact next.2 pl x y
        · exact first.2 _ x y
    · exact next.2 _ x y

/-- The genuine flag, reset countdown, wall/cue and both home
branches retain original A navigation and independent header digit,
including every actually writable countdown scratch row. -/
theorem texActualMovingEndingOtherPostRowsMaterial {p a b k g r:Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g):
    let C:=texActualR6ConcreteMovingPostBanksMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
    let Aobs:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let Bobs:=texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)
    TexActualEndingPostRowCustodyMaterial C.failedFlag Aobs Bobs ∧
    TexActualEndingPostRowCustodyMaterial C.lastFlag Aobs Bobs ∧
    TexActualEndingPostRowCustodyMaterial C.countdown Aobs Bobs ∧
    TexActualEndingPostRowCustodyMaterial C.wall Aobs Bobs ∧
    TexActualEndingPostRowCustodyMaterial C.decision Aobs Bobs ∧
    TexActualEndingPostRowCustodyMaterial C.failedReanchor Aobs Bobs ∧
    TexActualEndingPostRowCustodyMaterial C.lastHome Aobs Bobs := by
  intro C Aobs Bobs
  let A:=TexActualSuccessShiftA p a
  let B:=TexEpochRecordGuideSize r*TexFixedArithFullB p b
  let gr:=texEpochRecordGuidePos hg
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
  let G:=texCanonicalActualCountdownLens hk hg b0 hc hb hp hB hd hh hr E
  let guide:=fun w:Fin B=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
  let low:=fun w:Fin A=>rulerLowBit (unitRulerBits (Aobs w))
  let lane:Fin k:=⟨0,hk⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,scratchRaw,_⟩:=texCanonicalActualCountdownLensFields hk hg b0 hc hb hp hB hd hh hr E
  have scratch (w:Fin B)(v:Bool):Bobs (G.put w v)=Bobs w:=
    texActualHeaderDigitMirrorControlFactorMaterial hp hd hh hr gr _ _ (scratchRaw w v)
  have flag:TexActualEndingPostRowCustodyMaterial (texOriginalActualPostShiftFlagTable (b:=B) false) Aobs Bobs:=by
    constructor
    · intro q x y
      unfold texOriginalActualPostShiftFlagTable
      split
      · unfold Aobs texActualMovingStageNavReadMaterial
        rw [stationarySlotOld_word (by decide:0<2)]
      · rfl
    · intro q x y
      unfold texOriginalActualPostShiftFlagTable
      split <;> rfl
  have cue(j:Fin (k+1))(v:Bool)(w:Fin B):Bobs (texEpochLaneGuidePut D hg w j v)=Bobs w:=
    texActualHeaderDigitRawFactorMaterial hd hr gr _ _ (texEpochLaneGuidePutFields D hg w j v).2.2.2
  have saved:TexActualEndingPostRowCustodyMaterial (texOriginalActualSavedLeftRows (a:=A) hg false) Aobs Bobs:=by
    constructor
    · intro q x y; unfold texOriginalActualSavedLeftRows; split <;> rfl
    · intro q x y; unfold texOriginalActualSavedLeftRows; split
      · exact texActualHeaderDigitRawFactorMaterial hd hr gr _ _ (texEpochRecordLeftPutFields hg y false).2.2
      · rfl
  have guidePut(v:Bool):TexActualEndingPostRowCustodyMaterial (texOriginalActualShiftRetainedCueRows (a:=A) D hg lane v) Aobs Bobs:=by
    constructor
    · intro q x y; unfold texOriginalActualShiftRetainedCueRows; split <;> rfl
    · intro q x y; unfold texOriginalActualShiftRetainedCueRows; split
      · exact cue lane.castSucc v y
      · rfl
  have edgePut(v:Bool):TexActualEndingPostRowCustodyMaterial (texOriginalActualStationaryEdgeTable (a:=A) D hg v) Aobs Bobs:=by
    constructor
    · intro q x y; unfold texOriginalActualStationaryEdgeTable; split <;> rfl
    · intro q x y; unfold texOriginalActualStationaryEdgeTable; split
      · exact cue (Fin.last k) v y
      · rfl
  have copy:TexActualEndingPostRowCustodyMaterial (texOriginalActualCountdownCopyTable (a:=A) F G) Aobs Bobs:=by
    constructor
    · intro q x y; unfold texOriginalActualCountdownCopyTable; split <;> rfl
    · intro q x y; unfold texOriginalActualCountdownCopyTable; split
      · exact scratch y (F.digit y)
      · rfl
  have walk:TexActualEndingPostRowCustodyMaterial (texOriginalActualCountdownWalkTable G low) Aobs Bobs:=by
    constructor
    · intro q x y
      unfold texOriginalActualCountdownWalkTable
      split
      · rfl
      · split
        · rfl
        · split
          · unfold texSlotCounterAdvanceTable
            repeat' first | rfl | split
          · rfl
    · intro q x y
      unfold texOriginalActualCountdownWalkTable
      split
      · rfl
      · split
        · rfl
        · split
          · unfold texSlotCounterAdvanceTable
            split
            · exact scratch y _
            · split <;> rfl
          · rfl
  have decisionReturn:TexActualEndingPostRowCustodyMaterial
      (texOriginalActualCounterReturnBoth
        (phaseSpliceTable (taggedSeekTable .b .reverse (fun _ : Fin A=>false)
          (fun w=>texEpochLaneGuideRead D hg w lane.castSucc))
          (texOriginalActualShiftRetainedCueRows (a:=A) D hg lane false) (1:Fin 2) (0:Fin 2))) Aobs Bobs:=by
    have ret:=texActualEndingPostRowsSpliceMaterial
      (taggedSeekTable .b .reverse (fun _ : Fin A=>false) (fun w:Fin B=>texEpochLaneGuideRead D hg w lane.castSucc))
      (texOriginalActualShiftRetainedCueRows (a:=A) D hg lane false) (1:Fin 2) (0:Fin 2) Aobs Bobs
      (by constructor <;> intro q x y <;> unfold taggedSeekTable <;> repeat' first | rfl | split)
      (guidePut false)
    exact ⟨fun q x y=>ret.1 ⟨q.val%4,Nat.mod_lt _ (by decide)⟩ x y,
      fun q x y=>ret.2 ⟨q.val%4,Nat.mod_lt _ (by decide)⟩ x y⟩
  refine ⟨?_,flag,?_,?_,?_,?_,?_⟩
  · change TexActualEndingPostRowCustodyMaterial (texOriginalActualRetireSavedAndFlagTable hg false) Aobs Bobs
    unfold texOriginalActualRetireSavedAndFlagTable
    repeat' apply texActualEndingPostRowsSpliceMaterial
    · constructor <;> intro q x y <;> unfold texOriginalActualSavedLeftSeekRows <;> split <;> rfl
    · exact saved
    · exact flag
  · change TexActualEndingPostRowCustodyMaterial (texOriginalActualWritebackCountdownResetTable F G guide low) Aobs Bobs
    unfold texOriginalActualWritebackCountdownResetTable
    repeat' apply texActualEndingPostRowsSpliceMaterial
    all_goals first
      | exact copy
      | exact walk
      | (constructor <;> intro q x y <;> unfold texOriginalRetainedSeekParentRight <;> split <;> rfl)
      | (constructor <;> intro q x y <;> unfold texOriginalRetainedLeaveRightGuide <;> split <;> rfl)
      | (constructor <;> intro q x y <;> unfold texOriginalWritebackParkedBLeftTable <;> split <;> rfl)
  · change TexActualEndingPostRowCustodyMaterial (texOriginalActualWritebackInitialWallTable D hg) Aobs Bobs
    unfold texOriginalActualWritebackInitialWallTable
    repeat' apply texActualEndingPostRowsSpliceMaterial
    all_goals first
      | exact edgePut false
      | (constructor <;> intro q x y <;> unfold taggedSeekTable <;> repeat' first | rfl | split)
      | (constructor <;> intro q x y <;> unfold texOriginalActualRetainedLeaveLocalWLeft <;> split <;> rfl)
      | (constructor <;> intro q x y <;> unfold texOriginalActualRetainedLeaveStationaryEdge <;> split <;> rfl)
      | (constructor <;> intro q x y <;> unfold texOriginalActualShiftChildRightSeek <;> split <;> rfl)
  · change TexActualEndingPostRowCustodyMaterial (texOriginalActualMovingLastDecisionTable F D hg lane guide) Aobs Bobs
    unfold texOriginalActualMovingLastDecisionTable
    apply texActualEndingPostRowsStickyMaterial
    · repeat' apply texActualEndingPostRowsSpliceMaterial
      all_goals first
        | exact guidePut true
        | (constructor <;> intro q x y <;> unfold texOriginalRetainedSeekParentRight <;> split <;> rfl)
        | (constructor <;> intro q x y <;> unfold texOriginalRetainedLeaveRightGuide <;> split <;> rfl)
        | (constructor <;> intro q x y <;> unfold texOriginalWritebackParkedBLeftTable <;> split <;> rfl)
        | (constructor <;> intro q x y <;> unfold texOriginalActualLastCounterReadRows <;> split <;> rfl)
    · exact decisionReturn
  · change TexActualEndingPostRowCustodyMaterial (texOriginalActualMovingFailedReanchorTable F guide) Aobs Bobs
    unfold texOriginalActualMovingFailedReanchorTable
    repeat' apply texActualEndingPostRowsSpliceMaterial
    all_goals first
      | (constructor <;> intro q x y <;> unfold texOriginalRetainedSeekParentRight <;> split <;> rfl)
      | (constructor <;> intro q x y <;> unfold texOriginalRetainedLeaveRightGuide <;> split <;> rfl)
      | (constructor <;> intro q x y <;> unfold texOriginalWritebackParkedBLeftTable <;> split <;> rfl)
  · change TexActualEndingPostRowCustodyMaterial (texOriginalActualMovingLastHomeTable guide) Aobs Bobs
    unfold texOriginalActualMovingLastHomeTable
    constructor <;> intro q x y <;> unfold taggedSeekTable <;> repeat' first | rfl | split

end TwoTapes.Physical.Preparation
