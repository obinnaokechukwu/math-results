module
public import WindowTexPreparedLiftedLocalBankLaw

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- This is the already present full two-bit lane below the raw B
outer ruler and the independent consumed/spare pair. In particular
it is not the child's protected return field. -/
def texPreparedChildInnerStripeRaw {b : Nat} (hb : 0<UnitRulerB b)
    (w : Fin (ConsumedPackedB (UnitRulerB b))) : Fin 4 :=
  unitRulerBits (consumedPackedKeepB hb w)

def texPreparedChildPutInnerStripeRaw {b : Nat} (hb0 : 0<b) (hb : 0<UnitRulerB b)
    (w : Fin (ConsumedPackedB (UnitRulerB b))) (tag : Fin 4) :
    Fin (ConsumedPackedB (UnitRulerB b)) :=
  let inner := consumedPackedInner hb w
  let marked := unitRulerPack hb0 (unitRulerOld hb0 (consumedPackedKeepB hb w)) tag
  unitRulerPack (consumedInnerPositive _ hb) (unitRulerPack hb marked (unitRulerBits inner)) (unitRulerBits w)

theorem texPreparedChildPutInnerStripeRawFields {b : Nat} (hb0 : 0<b) (hb : 0<UnitRulerB b)
    (w : Fin (ConsumedPackedB (UnitRulerB b))) (tag : Fin 4) :
    let x := texPreparedChildPutInnerStripeRaw hb0 hb w tag
    texPreparedChildInnerStripeRaw hb x=tag ∧
    unitRulerOld hb0 (consumedPackedKeepB hb x)=unitRulerOld hb0 (consumedPackedKeepB hb w) ∧
    unitRulerBits (consumedPackedInner hb x)=unitRulerBits (consumedPackedInner hb w) ∧
    consumedPackedCount hb x=consumedPackedCount hb w ∧ unitRulerBits x=unitRulerBits w := by
  intro x
  let marked := unitRulerPack hb0 (unitRulerOld hb0 (consumedPackedKeepB hb w)) tag
  have outerFields := unitRulerPackFields (consumedInnerPositive _ hb)
    (unitRulerPack hb marked (unitRulerBits (consumedPackedInner hb w))) (unitRulerBits w)
  have inner : consumedPackedInner hb x=unitRulerPack hb marked (unitRulerBits (consumedPackedInner hb w)) :=
    outerFields.1
  have innerFields := unitRulerPackFields hb marked (unitRulerBits (consumedPackedInner hb w))
  have keep : consumedPackedKeepB hb x=marked := by
    change unitRulerOld hb (consumedPackedInner hb x)=marked
    exact (congrArg (unitRulerOld hb) inner).trans innerFields.1
  have bits : unitRulerBits (consumedPackedInner hb x)=unitRulerBits (consumedPackedInner hb w) :=
    (congrArg unitRulerBits inner).trans innerFields.2
  have markedFields := unitRulerPackFields hb0 (unitRulerOld hb0 (consumedPackedKeepB hb w)) tag
  exact ⟨(congrArg unitRulerBits keep).trans markedFields.2,
    (congrArg (unitRulerOld hb0) keep).trans markedFields.1,
    bits,congrArg rulerLowBit bits,outerFields.2⟩

/-- Reuse the same already-installed prepared child alphabet. For a
striped cell, the caller must still supply the original lane-specific
write lease; no head-read or multi-plane permission is inferred. -/
def texPreparedChildPutInnerStripe {b p : Nat} (hb0 : 0<b) (hb : 0<UnitRulerB b)
    (hB : 0<ConsumedPackedB (UnitRulerB b)) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b)))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b))))))
    (w : Fin (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b)))) (tag : Fin 4) :
    Fin (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b))) :=
  let old := texPreparedChildRawB hB hp hbody hret w
  texPreparedChildReplaceRawB hB hp hbody hret w (texPreparedChildPutInnerStripeRaw hb0 hb old tag)

theorem texPreparedChildPutInnerStripeFields {b p : Nat} (hb0 : 0<b) (hb : 0<UnitRulerB b)
    (hB : 0<ConsumedPackedB (UnitRulerB b)) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b)))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b))))))
    (w : Fin (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b)))) (tag : Fin 4) :
    let x := texPreparedChildPutInnerStripe hb0 hb hB hp hbody hret w tag
    let old := texPreparedChildRawB hB hp hbody hret w
    let new := texPreparedChildRawB hB hp hbody hret x
    let oldHeader := unitRulerOld hret w
    let newHeader := unitRulerOld hret x
    let oldBody := texHeaderBody hbody oldHeader
    let newBody := texHeaderBody hbody newHeader
    texPreparedChildInnerStripeRaw hb new=tag ∧
    unitRulerOld hb0 (consumedPackedKeepB hb new)=unitRulerOld hb0 (consumedPackedKeepB hb old) ∧
    unitRulerBits (consumedPackedInner hb new)=unitRulerBits (consumedPackedInner hb old) ∧
    consumedPackedCount hb new=consumedPackedCount hb old ∧ unitRulerBits new=unitRulerBits old ∧
    stationaryTaggedSlotData hp newBody=stationaryTaggedSlotData hp oldBody ∧
    stationaryTaggedSlotLast newBody=stationaryTaggedSlotLast oldBody ∧
    unitRulerBits (stationaryTaggedSlotOld hp newBody)=unitRulerBits (stationaryTaggedSlotOld hp oldBody) ∧
    texHeaderFlags hbody newHeader=texHeaderFlags hbody oldHeader ∧ unitRulerBits newHeader=unitRulerBits oldHeader ∧
    unitRulerBits x=unitRulerBits w := by
  intro x old new oldHeader newHeader oldBody newBody
  let stripe := texPreparedChildPutInnerStripeRaw hb0 hb old tag
  obtain ⟨raw,data,last,guide,flags,token,ret⟩ :=
    texPreparedChildReplaceRawBBankFields hB hp hbody hret w stripe
  obtain ⟨stamp,keepShelf,keepPair,keepCount,keepRuler⟩ :=
    texPreparedChildPutInnerStripeRawFields hb0 hb old tag
  have actual : new=stripe := raw
  exact ⟨(congrArg (texPreparedChildInnerStripeRaw hb) actual).trans stamp,
    (congrArg (fun y => unitRulerOld hb0 (consumedPackedKeepB hb y)) actual).trans keepShelf,
    (congrArg (fun y => unitRulerBits (consumedPackedInner hb y)) actual).trans keepPair,
    (congrArg (consumedPackedCount hb) actual).trans keepCount,
    (congrArg unitRulerBits actual).trans keepRuler,data,last,guide,flags,token,ret⟩

end TwoTapes.Physical.Preparation
