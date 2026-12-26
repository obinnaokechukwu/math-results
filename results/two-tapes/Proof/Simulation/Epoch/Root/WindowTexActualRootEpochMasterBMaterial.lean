module
public import WindowTexActualRootSelectedDeepBReplaceMaterial
public import WindowTexActualSharedUnitRawSetterMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Once chosen protected deepest B master ruler. The underlying
base data is kept, independently of every recursive scratch
ruler, caller/header, or logic lane. -/
def texActualRootEpochMasterBReadMaterial {base p h : Nat}
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hp : 0<p)
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) : Fin (UnitRulerB base) :=
  texActualRootSelectedDeepBReadMaterial h0 hc hb hp hB hd hr hg w

def texActualRootEpochMasterBPutMaterial {base p h : Nat}
    (hbase : 0<base)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hp : 0<p)
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) (lo hi : Bool) : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) :=
  let old:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w
  texActualRootSelectedDeepBReplaceMaterial h0 hc hb hp hB hd hr hg w
    (unitRulerPack hbase (unitRulerOld hbase old) (rulerTwoBits lo hi))

theorem texActualRootEpochMasterBPutFieldsMaterial {base p h : Nat}
    (hbase : 0<base)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hp : 0<p)
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) (lo hi : Bool) :
    let read:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    let out:=texActualRootEpochMasterBPutMaterial hbase h0 hc hb hp hB hd hr hg w lo hi
    rulerLowBit (unitRulerBits (read out))=lo ∧ rulerHighBit (unitRulerBits (read out))=hi ∧
    unitRulerOld hbase (read out)=unitRulerOld hbase (read w) ∧
    stationarySlotPayload (texEpochRecordGuidePos hg) out=stationarySlotPayload (texEpochRecordGuidePos hg) w :=by
  intro read out
  let next:=unitRulerPack hbase (unitRulerOld hbase (read w)) (rulerTwoBits lo hi)
  have f:=texActualRootSelectedDeepBReplaceFieldsMaterial h0 hc hb hp hB hd hr hg w next
  have eq : read out=next:=f.1
  have bits:=unitRulerPackFields hbase (unitRulerOld hbase (read w)) (rulerTwoBits lo hi)
  rw [eq,bits.2]
  exact ⟨(rulerTwoBitsRead lo hi).1,(rulerTwoBitsRead lo hi).2,bits.1,f.2.1⟩

/-- Exact physical raw observer factorization: retaining the
native raw shared-unit observer's tail (the logical tuple is
excluded) retains the actual protected deepest B master word.
Thus the actual selected lane copy and root end author can
transport the true master ruler without a scratch equality. -/
theorem texActualRootEpochMasterBOfStationaryObserverMaterial {base p h : Nat}
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hp : 0<p)
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (x y : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (held : (texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) x).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) y).2) :
    texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg x=
      texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg y :=by
  let gr:=texEpochRecordGuidePos hg
  have tagOld : stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr x)))=
      stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr y))) :=
    congrArg Prod.fst held
  have rawOld : texPreparedChildRawB hB hp hd hr (stationarySlotOld gr x)=
      texPreparedChildRawB hB hp hd hr (stationarySlotOld gr y) :=by
    unfold texPreparedChildRawB texNestedGuideBody
    rw [tagOld]
  have secondOld : texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr x)=
      texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr y) :=by
    unfold texFixedSecondBRead
    dsimp only
    rw [rawOld]
  unfold texActualRootEpochMasterBReadMaterial texActualRootSelectedDeepBReadMaterial texSelectedStartupDeepB texFixedArithBRead
  rw [secondOld]

end TwoTapes.Physical.Preparation
