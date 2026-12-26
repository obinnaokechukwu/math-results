module
public import WindowTexOriginalArithmeticWidthStageRows
public import WindowTexFixedActualSecondCountCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal already allocated inner A width word. The other two
ruler layers are not the width lane. -/
def texFixedActualOriginalWidthRead {a r : Nat}
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    (w : Fin (TexFixedSecondFullA r (UnitRulerB a))) : Fin (UnitRulerB a) :=
  unitRulerOld hw (texFixedSecondARead ha hA hr w)

/-- The genuine original width-stage write on the actual inner
A lane, via the already verified concrete second-field setter. -/
def texFixedActualOriginalWidthStagePut {a r : Nat}
    (ha0 : 0<a) (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    (w : Fin (TexFixedSecondFullA r (UnitRulerB a))) (lo hi : Bool) :
    Fin (TexFixedSecondFullA r (UnitRulerB a)) :=
  let v := texFixedSecondARead ha hA hr w
  let new := texOriginalWidthStagePut ha0 (unitRulerOld hw v) lo hi
  texFixedSecondAReplace ha hA hr w (unitRulerPack hw new (unitRulerBits v))

theorem texFixedActualOriginalWidthStageReadback {a r : Nat}
    (ha0 : 0<a) (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    (w : Fin (TexFixedSecondFullA r (UnitRulerB a))) (lo hi : Bool) :
    let read := texFixedActualOriginalWidthRead hw ha hA hr
    let put := texFixedActualOriginalWidthStagePut ha0 hw ha hA hr
    read (put w lo hi)=texOriginalWidthStagePut ha0 (read w) lo hi ∧
    unitRulerBits (texFixedSecondARead ha hA hr (put w lo hi))=
      unitRulerBits (texFixedSecondARead ha hA hr w) ∧
    unitRulerBits (texPreparedChildRawA hA hr (put w lo hi))=
      unitRulerBits (texPreparedChildRawA hA hr w) := by
  intro read put
  let second:=texFixedSecondARead ha hA hr w
  let nextWidth:=texOriginalWidthStagePut ha0 (read w) lo hi
  let nextSecond:=unitRulerPack hw nextWidth (unitRulerBits second)
  have actual:put w lo hi=texFixedSecondAReplace ha hA hr w nextSecond:=rfl
  have secondRead:texFixedSecondARead ha hA hr (put w lo hi)=nextSecond:=by
    rw [actual]
    exact texFixedSecondAReplaceRead ha hA hr w nextSecond
  refine ⟨?_,?_,?_⟩
  · change unitRulerOld hw (texFixedSecondARead ha hA hr (put w lo hi))=nextWidth
    rw [secondRead]
    exact (unitRulerPackFields hw nextWidth (unitRulerBits second)).1
  · rw [secondRead]
    exact (unitRulerPackFields hw nextWidth (unitRulerBits second)).2
  · rw [actual]
    unfold texFixedSecondAReplace
    rw [(texPreparedChildReplaceRawAFields hA hr w _).1]
    exact (unitRulerPackFields ha nextSecond (unitRulerBits (texPreparedChildRawA hA hr w))).2

end TwoTapes.Physical.Preparation
