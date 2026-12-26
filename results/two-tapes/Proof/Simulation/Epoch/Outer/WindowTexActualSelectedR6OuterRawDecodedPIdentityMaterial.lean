module
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualR6StartupSentinelAddressesMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial
public import WindowTexUnitSplitOriginalControl

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The inner selected count-codec token used by actual recursive
R6 programs is literally the outer raw packed header reader.
This is equality as total finite-word functions, from the native
selected reader proof, not agreement only on attained words. -/
theorem texActualSelectedRawDecodedTokenFunctionMaterial {a b r p pa pb h k g : Nat}
    (hA : 0<ConsumedPackedA a) (hrA : 0<r) (hb : 0<b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb) (E : Fin p≃(Fin k→Fin g×Bool)) (kPos : 0<k) :
    let gr:=texEpochRecordGuidePos hg
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let H:=texChildHeaderPackedWriter hd
    (fun w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>U.token (U.keepB w))=
      (fun w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>H.token (unitRulerOld hr (stationarySlotOld gr w))) :=by
  intro gr base U H
  funext w
  let j : Fin k:=⟨0,kPos⟩
  exact (texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E w j).2.2.1

/-- Exact identity of the outer base/opener S/P and the inner
recursive S/P when their literal complete R6 core and eight
epoch banks are the same. The producer/live/done indices use
the native phase-splice embeddings of the allocator and actual
home scan, and the outer root entry/zero/peek/return are the
actual R6 singleton dispatcher modes. This theorem does not
supply the unfinished concrete moving and later bank factories. -/
theorem texActualR6OuterInnerSentinelProgramIdentityMaterial {q a b opening closing u v k g : Nat}
    (W : TexActualR6CoreWidthsMaterial) (allocatorStop : Fin W.startupModes)
    (core : Table (q+texActualR6CoreExtraMaterial W) (2*a) b)
    (caller : Fin b→Fin 4) (innerToken outerToken : Fin b→Bool) (sameToken : innerToken=outerToken)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (home low : Fin a→Bool)
    (launch : Fin u) (high : Fin (2*a)→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g) (TexTwoTapeOriginalWord (2*a) b) (Fin g)) :
    let extra:=texActualEpochGlobalExtraMaterial opening closing
    let peek:=texActualR6PeekModeMaterial q W
    let rootEntry:=texActualR6PreparedModeMaterial q W
    let zeroOld:=texActualR6ZeroModeMaterial q W
    let retOld:=texActualR6ReturnedModeMaterial q W
    let producerOld:=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop)
    let liveOld:=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelHomeLocalMaterial W 0)
    let doneOld:=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelHomeLocalMaterial W 1)
    let innerS:=texActualEpochSentinelTableMaterial core caller innerToken T peek rootEntry zeroOld
      (texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop)
      (texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0)
      (texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1) home low
    let outerS:=texActualEpochSentinelTableMaterial core caller outerToken T peek rootEntry zeroOld
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let zero:=texActualEpochSentinelOldModeMaterial opening closing zeroOld
    let returned:=texActualEpochSentinelOldModeMaterial opening closing retOld
    innerS=outerS ∧ texUnitSplitOriginalProgram innerS zero returned launch high unit=
      texUnitSplitOriginalProgram outerS zero returned launch high unit :=by
  intro extra peek rootEntry zeroOld retOld producerOld liveOld doneOld innerS outerS zero returned
  have eq : innerS=outerS:=by
    exact congrArg (fun tok : Fin b→Bool=>texActualEpochSentinelTableMaterial core caller tok T peek rootEntry zeroOld
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low) sameToken
  exact ⟨eq,congrArg (fun table=>texUnitSplitOriginalProgram table zero returned launch high unit) eq⟩

end TwoTapes.Physical.Preparation
