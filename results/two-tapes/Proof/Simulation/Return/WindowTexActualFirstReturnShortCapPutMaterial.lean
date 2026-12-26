module
public import WindowTexActualSelectedFirstStageAReadCoreMaterial
public import WindowTexActualFirstReturnRepaintPutMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Reauthor the existing selected second-short A ruler, using the
actual B ruler's two physical bits. Only that short digit changes;
the complete old nested body, allocated slot nav, long/header/data
and both independent endpoints remain untouched. -/
def texActualFirstReturnShortCapPutMaterial {p a : Nat}
    (hp : 0<p) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (w : Fin (2*TexSelectedAllocatorFullA p a)) (lo hi : Bool) :
    Fin (2*TexSelectedAllocatorFullA p a) :=
  let old:=stationarySlotOld (by decide : 0<2) w
  let short:=texFixedSecondARead ha hA hp old
  let fresh:=unitRulerPack hw (unitRulerOld hw short) (rulerTwoBits lo hi)
  stationarySlotWord (stationarySlotPayload (by decide : 0<2) w)
    (texFixedSecondAReplace ha hA hp old fresh)

theorem texActualFirstReturnShortCapPutFieldsMaterial {p a : Nat}
    (hp : 0<p) (ha0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (w : Fin (2*TexSelectedAllocatorFullA p a)) (lo hi : Bool) :
    let out:=texActualFirstReturnShortCapPutMaterial hp hw ha hA w lo hi
    let old:=stationarySlotOld (by decide : 0<2) w
    let new:=stationarySlotOld (by decide : 0<2) out
    rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp new))=lo ∧
    rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp new))=hi ∧
    texSelectedAllocatorNavRead hN hw ha hA hp new=texSelectedAllocatorNavRead hN hw ha hA hp old ∧
    texSelectedStartupDeepA ha0 hN hw ha hA hp new=texSelectedStartupDeepA ha0 hN hw ha hA hp old ∧
    texSelectedAllocatorAOuter hA hp new=texSelectedAllocatorAOuter hA hp old ∧
    unitRulerBits (texPreparedChildRawA hA hp new)=unitRulerBits (texPreparedChildRawA hA hp old) ∧
    unitRulerOld hw (texFixedSecondARead ha hA hp new)=unitRulerOld hw (texFixedSecondARead ha hA hp old) ∧
    stationarySlotPayload (by decide : 0<2) out=stationarySlotPayload (by decide : 0<2) w := by
  intro out old new
  let short:=texFixedSecondARead ha hA hp old
  let fresh:=unitRulerPack hw (unitRulerOld hw short) (rulerTwoBits lo hi)
  let raw:=texFixedSecondAReplace ha hA hp old fresh
  have same : new=raw := stationarySlotOld_word (by decide : 0<2) _ _
  have outer : stationarySlotPayload (by decide : 0<2) out=stationarySlotPayload (by decide : 0<2) w :=
    stationarySlotPayload_word (by decide : 0<2) _ _
  have shortRead : texFixedSecondARead ha hA hp new=fresh := by
    rw [same]
    exact texFixedSecondAReplaceRead ha hA hp old fresh
  have bits : unitRulerBits (texFixedSecondARead ha hA hp new)=rulerTwoBits lo hi := by
    rw [shortRead]
    exact (unitRulerPackFields hw (unitRulerOld hw short) (rulerTwoBits lo hi)).2
  have body : unitRulerOld hw (texFixedSecondARead ha hA hp new)=unitRulerOld hw short := by
    rw [shortRead]
    exact (unitRulerPackFields hw (unitRulerOld hw short) (rulerTwoBits lo hi)).1
  have nav : texSelectedAllocatorNavRead hN hw ha hA hp new=texSelectedAllocatorNavRead hN hw ha hA hp old :=
    congrArg (unitRulerOld hN) body
  let rawBody:=unitRulerPack ha fresh (unitRulerBits (texPreparedChildRawA hA hp old))
  have readRaw : raw=texPreparedChildReplaceRawA hA hp old rawBody := rfl
  have fields:=texPreparedChildReplaceRawAFields hA hp old rawBody
  have retainedOuter : texSelectedAllocatorAOuter hA hp new=texSelectedAllocatorAOuter hA hp old := by
    rw [same,readRaw]
    exact Prod.ext fields.2.1 (Prod.ext fields.2.2.1 (Prod.ext fields.2.2.2.1 (Prod.ext fields.2.2.2.2.1 fields.2.2.2.2.2)))
  have long : unitRulerBits (texPreparedChildRawA hA hp new)=unitRulerBits (texPreparedChildRawA hA hp old) := by
    rw [same,readRaw]
    have r : texPreparedChildRawA hA hp (texPreparedChildReplaceRawA hA hp old rawBody)=rawBody := fields.1
    rw [r]
    exact (unitRulerPackFields ha fresh (unitRulerBits (texPreparedChildRawA hA hp old))).2
  exact ⟨(congrArg rulerLowBit bits).trans (rulerTwoBitsRead lo hi).1,
    (congrArg rulerHighBit bits).trans (rulerTwoBitsRead lo hi).2,nav,
    congrArg (consumedPackedKeepB ha0) nav,retainedOuter,long,body,outer⟩

/-- The new short ruler survives the existing actual compact
source staging because the old compact word is literally kept.
This is distinct from the allocated Nav preservation. -/
theorem texActualFirstReturnStageShortHeldMaterial {p a : Nat}
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (x y : Fin (2*TexSelectedAllocatorFullA p a))
    (held : stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) x))=
      stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) y))) :
    texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) x)=
      texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) y) := by
  have xRead := (texActualSelectedFirstStageAReads hp hN hw ha hA x).1
  have yRead := (texActualSelectedFirstStageAReads hp hN hw ha hA y).1
  exact xRead.symm.trans ((congrArg (texActualSelectedFirstStageShortRead ha hA) held).trans yRead)

end TwoTapes.Physical.Preparation
