module
public import WindowTexActualR6EnlargedCleanGuidedFullStartupProjectionMaterial
public import WindowTexActualR6PreparedFullStartupPaidPrefixMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Mount the newly *clean-stamped* raw startup component itself in the
same revised core/epoch/sentinel program. The true old raw measured
first-hit is transported to this exact chosen stamped full, using
its native raw B projection. The actual prepared row is paid once;
then every paid prefix is the *stamped* local run, with whole A,
raw B and head poses agreeing with the objectively measured old
local source. The complete distinct clean-stamped fixed P is not asserted equal to
the old one. The actual physical mirror field is the new output,
not presumed present in the old tape. -/
theorem texActualR6PreparedEnlargedCleanGuidedFullStartupPaidPrefixMaterial {q a p b h opening closing u v k g : Nat}
    (W : TexActualR6CoreWidthsMaterial) (D : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b))
    (raw : Table W.startupModes a (TexActualR6DecoderRawBMaterial p b))
    (shortLow : Fin (2*a)→Bool)
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W)→Fin (2*a)→Fin (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home low : Fin a→Bool)
    (wPos : 0<W.startupModes)
    (launch : Fin u) (high : Fin (2*a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b)) (Fin g))
    (c : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (fixed : Fin v) (ordinal coin cursor cut : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (positiveToken : texPositiveChildStartInReservedB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB c.headB))=true) :
    let gr:=texEpochRecordGuidePos hg
    let oldFull:=texActualSelectedOuterStartupTable hg raw
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg W.blocks raw shortLow
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let loc:=texActualR6StartupSentinelProducerLocalMaterial W
    let cm:=fun i : Fin W.startupModes=>texActualR6CoreModeMaterial q W 0 (loc i)
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i : Fin W.startupModes=>lift (cm i)
    let cfg:=fun x : Configuration W.startupModes (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b)=>
      (⟨mode x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration Q (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b))
    let prep:=texActualR6PreparedModeMaterial q W
    let ret:=texActualR6ReturnedModeMaterial q W
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h) (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let seed : Configuration W.startupModes (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b):=
      ⟨⟨0,wPos⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let P:=texUnitSplitOriginalProgram S (lift zero) (lift ret) launch high unit
    let R:=run S c
    let wrap (x : Configuration Q (2*a) (TexEpochRecordGuideSize h*TexActualR6DecoderRawBMaterial p b)) :=
      texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    c.state=lift prep →
    (∀ t<cut,(run oldFull seed t).state≠allocatorStop) →
    (run oldFull seed cut).state=allocatorStop →
    R 1=cfg seed ∧
    (∀ t≤cut,R (t+1)=cfg (run full seed t)) ∧
    (∀ t≤cut,(R (t+1)).tapeA=(run oldFull seed t).tapeA ∧
      (R (t+1)).headA=(run oldFull seed t).headA ∧ (R (t+1)).headB=(run oldFull seed t).headB ∧
      ∀ z,stationarySlotOld gr ((R (t+1)).tapeB z)=stationarySlotOld gr ((run oldFull seed t).tapeB z)) ∧
    (R (cut+1)).state=Fin.castSucc prod ∧
    (∀ t≤cut+1,(R t).state≠lift zero) ∧
    (∀ t≤cut+1,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) := by
  intro gr oldFull full E Q core loc cm lift mode cfg prep ret peek zero prod live done code S seed P R wrap atPrep early hit
  have oldStop:=texActualR6EnlargedCleanGuidedFullStartupFirstStopMaterial D hg W.blocks raw shortLow seed allocatorStop cut early hit
  have actual:=texActualR6PreparedFullStartupPaidPrefixMaterial W gr hd hr old full allocatorStop oldA H B
    ingressEntry direct suffix repaintStart movingEntry token T rootEntry home low wPos launch high unit c
    source coins fixed ordinal coin cursor cut latch positiveToken atPrep oldStop.1 oldStop.2
  obtain ⟨entry,mounted,finalMode,safe,work⟩:=actual
  have physical (t : Nat) (ht : t≤cut) :
      (R (t+1)).tapeA=(run oldFull seed t).tapeA ∧
      (R (t+1)).headA=(run oldFull seed t).headA ∧ (R (t+1)).headB=(run oldFull seed t).headB ∧
      ∀ z,stationarySlotOld gr ((R (t+1)).tapeB z)=stationarySlotOld gr ((run oldFull seed t).tapeB z) := by
    have source:=texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial D hg W.blocks raw shortLow seed t
    have eq : R (t+1)=cfg (run full seed t) :=mounted t ht
    rw [eq]
    exact ⟨source.2.2.1,source.2.2.2.1,source.2.2.2.2.1,source.2.2.2.2.2⟩
  exact ⟨entry,mounted,physical,finalMode,safe,work⟩

end TwoTapes.Physical.Preparation
