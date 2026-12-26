module
public import WindowTexFixedActualSecondCountCodec
public import WindowTexSmallFourSlotDedicatedArithmeticAuthor
public import WindowUnaryStationarySlotPayloadCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

abbrev TexFixedArithBase (b : Nat) := ConsumedPackedB (2*b)
abbrev TexFixedArithRaw (b : Nat) :=
  ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
abbrev TexFixedArithFullB (p b : Nat) := TexFixedSecondFullB p (TexFixedArithBase b)

/-- The arithmetic digits are beneath the second ruler's own two
planes, and beneath the first long/short/header fields. Bp is the
original one-bit payload below both arithmetic planes. -/
def texFixedArithBRead {b p : Nat} (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) : Fin (TexFixedArithBase b) :=
  consumedPackedKeepB hc (texFixedSecondBRead hb hp hB hbody hret w)

def texFixedArithBReplace {b p : Nat} (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) (digit : Fin (TexFixedArithBase b)) : Fin (TexFixedArithFullB p b) :=
  let second := texFixedSecondBRead hb hp hB hbody hret w
  let inner := consumedPackedInner hc second
  let changed := unitRulerPack (consumedInnerPositive _ hc)
    (unitRulerPack hc digit (unitRulerBits inner)) (unitRulerBits second)
  texFixedSecondBReplace hb hp hB hbody hret w changed

theorem texFixedArithBReplaceReadAndHoldsRuler {b p : Nat} (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) (digit : Fin (TexFixedArithBase b)) :
    let z := texFixedArithBReplace hc hb hp hB hbody hret w digit
    let shelf := texFixedSecondFirstShortShelf hb hp hB hbody hret
    texFixedArithBRead hc hb hp hB hbody hret z=digit ∧
    unitRulerBits (texFixedSecondBRead hb hp hB hbody hret z)=
      unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w) ∧
    unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret z))=
      unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret w)) ∧
    unaryShortShelfActive hb (shelf z)=unaryShortShelfActive hb (shelf w) ∧
    unaryShortShelfFirst (shelf z)=unaryShortShelfFirst (shelf w) ∧
    unaryShortShelfLast (shelf z)=unaryShortShelfLast (shelf w) := by
  intro z shelf
  let second := texFixedSecondBRead hb hp hB hbody hret w
  let inner := consumedPackedInner hc second
  let nested := unitRulerPack hc digit (unitRulerBits inner)
  let changed := unitRulerPack (consumedInnerPositive _ hc) nested (unitRulerBits second)
  have exactSecond : texFixedSecondBRead hb hp hB hbody hret z=changed :=
    texFixedSecondBReplaceRead hb hp hB hbody hret w changed
  have top := unitRulerPackFields (consumedInnerPositive _ hc) nested (unitRulerBits second)
  have innerRead : consumedPackedInner hc changed=nested := top.1
  have mid := unitRulerPackFields hc digit (unitRulerBits inner)
  obtain ⟨live,first,last⟩ := texFixedSecondBReplaceKeepsActualShortBits hb hp hB hbody hret w changed
  refine ⟨?_,?_,?_,live,first,last⟩
  · unfold texFixedArithBRead consumedPackedKeepB
    rw [exactSecond,innerRead]
    exact mid.1
  · rw [exactSecond]
    exact top.2
  · rw [exactSecond,innerRead]
    exact mid.2

/-- Concrete old observation for the allocator: genuine Bp bit plus
the actual lower second ruler pair. No synthetic chart is set up by
this semantic packing; both are read from the scanned physical word. -/
def texFixedArithAllocatorOldView {b p : Nat} (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) : Fin (2*4) :=
  stationarySlotWord
    (stationarySlotPayload (by decide : 0<2)
      (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret w)))
    (unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w))

def texFixedActualArithAllocatorLens {b p : Nat} (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    TexSlotCounterLens (TexFixedArithFullB p b) (2*4) := by
  let P := texFixedArithBRead hc hb hp hB hbody hret
  let write := texFixedArithBReplace hc hb hp hB hbody hret
  let F := texDedicatedSlotCounterLens h0
  let Q := texFixedArithAllocatorOldView h0 hc hb hp hB hbody hret
  let put (w : Fin (TexFixedArithFullB p b)) (v : Bool) := write w (F.put (P w) v)
  have readBack (w v) : P (put w v)=F.put (P w) v :=
    (texFixedArithBReplaceReadAndHoldsRuler hc hb hp hB hbody hret w (F.put (P w) v)).1
  refine {
    digit := F.digit∘P
    put := put
    lo := F.lo∘P
    hi := F.hi∘P
    oldWord := Q
    digitPut := ?_
    loPut := ?_
    hiPut := ?_
    oldPut := ?_ }
  · intro w v
    change F.digit (P (put w v))=v
    rw [readBack]
    exact F.digitPut _ _
  · intro w v
    change F.lo (P (put w v))=F.lo (P w)
    rw [readBack]
    exact F.loPut _ _
  · intro w v
    change F.hi (P (put w v))=F.hi (P w)
    rw [readBack]
    exact F.hiPut _ _
  · intro w v
    have pair : unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (put w v))=
        unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w) :=
      (texFixedArithBReplaceReadAndHoldsRuler hc hb hp hB hbody hret w (F.put (P w) v)).2.1
    change stationarySlotWord
      (stationarySlotPayload (by decide : 0<2) (F.oldWord (P (put w v))))
      (unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (put w v)))=
      stationarySlotWord (stationarySlotPayload (by decide : 0<2) (F.oldWord (P w)))
      (unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w))
    rw [readBack,F.oldPut,pair]

theorem texFixedActualAllocatorDecodesBpAndSecondRuler {b p : Nat} (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) :
    let F := texFixedActualArithAllocatorLens h0 hc hb hp hB hbody hret
    stationarySlotPayload (by decide : 0<2) (F.oldWord w)=
      stationarySlotPayload (by decide : 0<2)
        (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret w)) ∧
    stationarySlotOld (by decide : 0<2) (F.oldWord w)=
      unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w) := by
  intro F
  exact ⟨stationarySlotPayload_word (by decide : 0<2) _ _,
    stationarySlotOld_word (by decide : 0<2) _ _⟩

end TwoTapes.Physical.Preparation
