module
public import WindowTexPreparedChildBInnerStripeLens
public import WindowUnaryShortShelfRows

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Write only the three short-shelf bits already underneath the
long stripe and raw scheduler digits. -/
def texPreparedChildPutInnerShortShelf {d p : Nat} (hd : 0<d)
    (hs : 0<UnaryShortShelfB d) (hb : 0<UnitRulerB (UnaryShortShelfB d))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d)))))))
    (w : Fin (TexPreparedChildB p (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))))) (live first last : Bool) :=
  let raw := texPreparedChildRawB hB hp hbody hret w
  let stripe := consumedPackedKeepB hb raw
  let shelf := unaryShortShelfStamp hd (unitRulerOld hs stripe) live first last
  let next := unitRulerPack hs shelf (unitRulerBits stripe)
  let nextRaw := unitRulerPack (consumedInnerPositive _ hb)
    (unitRulerPack hb next (unitRulerBits (consumedPackedInner hb raw))) (unitRulerBits raw)
  texPreparedChildReplaceRawB hB hp hbody hret w nextRaw

theorem texPreparedChildPutInnerShortShelfFields {d p : Nat} (hd : 0<d)
    (hs : 0<UnaryShortShelfB d) (hb : 0<UnitRulerB (UnaryShortShelfB d))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d)))))))
    (w : Fin (TexPreparedChildB p (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))))) (live first last : Bool) :
    let v := texPreparedChildPutInnerShortShelf hd hs hb hB hp hbody hret w live first last
    let old := texPreparedChildRawB hB hp hbody hret w
    let new := texPreparedChildRawB hB hp hbody hret v
    let oldStripe := consumedPackedKeepB hb old
    let newStripe := consumedPackedKeepB hb new
    unitRulerOld hs newStripe=unaryShortShelfStamp hd (unitRulerOld hs oldStripe) live first last ∧
    unitRulerBits newStripe=unitRulerBits oldStripe ∧
    consumedPackedCount hb new=consumedPackedCount hb old ∧ unitRulerBits new=unitRulerBits old ∧
    unitRulerBits v=unitRulerBits w := by
  intro v old new oldStripe newStripe
  let shelf := unaryShortShelfStamp hd (unitRulerOld hs oldStripe) live first last
  let next := unitRulerPack hs shelf (unitRulerBits oldStripe)
  let inner := unitRulerPack hb next (unitRulerBits (consumedPackedInner hb old))
  let raw := unitRulerPack (consumedInnerPositive _ hb) inner (unitRulerBits old)
  obtain ⟨rawExact,_,_,_,_,_,returned⟩ :=
    texPreparedChildReplaceRawBBankFields hB hp hbody hret w raw
  have rawEq : new=raw := rawExact
  have newInner : consumedPackedInner hb new=inner :=
    (congrArg (consumedPackedInner hb) rawEq).trans (unitRulerPackFields (consumedInnerPositive _ hb) inner _).1
  have stripeEq : newStripe=next := by
    change unitRulerOld hb (consumedPackedInner hb new)=next
    exact (congrArg (unitRulerOld hb) newInner).trans (unitRulerPackFields hb next _).1
  have heldInner : unitRulerBits (consumedPackedInner hb new)=unitRulerBits (consumedPackedInner hb old) :=
    (congrArg unitRulerBits newInner).trans (unitRulerPackFields hb next _).2
  exact ⟨(congrArg (unitRulerOld hs) stripeEq).trans (unitRulerPackFields hs shelf _).1,
    (congrArg unitRulerBits stripeEq).trans (unitRulerPackFields hs shelf _).2,
    congrArg rulerLowBit heldInner,
    (congrArg unitRulerBits rawEq).trans (unitRulerPackFields (consumedInnerPositive _ hb) inner _).2,
    returned⟩

end TwoTapes.Physical.Preparation
