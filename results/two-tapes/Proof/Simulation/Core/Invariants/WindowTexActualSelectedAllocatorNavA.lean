module
public import WindowTexFixedActualOriginalWidthStage
public import WindowTexPreparedChildRawAStartupCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/- Literal original raw Nav author extracted from exact historical
WindowTexOrdinaryWidthProtectedForwardCounterAndNav under distinct
names. The actual new selected width carrier is used below, not the
obsolete full bank or an unproved legacy alias. -/
/-- Two new A planes keep the whole original A word below them.
One plane labels the slot endpoint pair. The other marks A1 exactly
on the first cell of slot 1, and is cleared at all other painted cells. -/
def texSelectedAllocatorRawNavPut {a : Nat} (ha : 0<a)
    (firstSlot : Bool) (x : Fin (ConsumedPackedB a)) (l h : Bool) : Fin (ConsumedPackedB a) :=
  unitRulerPack (consumedInnerPositive a ha)
    (unitRulerPack ha (consumedPackedKeepB ha x) (rulerTwoBits (firstSlot && l) false))
    (rulerTwoBits l h)

def texSelectedAllocatorRawOrigin {a : Nat} (ha : 0<a) (x : Fin (ConsumedPackedB a)) : Bool :=
  rulerLowBit (unitRulerBits (consumedPackedInner ha x))

theorem texSelectedAllocatorRawNavFields {a : Nat} (ha : 0<a)
    (firstSlot : Bool) (x : Fin (ConsumedPackedB a)) (l h : Bool) :
    let y := texSelectedAllocatorRawNavPut ha firstSlot x l h
    consumedPackedKeepB ha y=consumedPackedKeepB ha x ∧
    rulerLowBit (unitRulerBits y)=l ∧ rulerHighBit (unitRulerBits y)=h ∧
    texSelectedAllocatorRawOrigin ha y=(firstSlot && l) := by
  intro y
  let mid := unitRulerPack ha (consumedPackedKeepB ha x) (rulerTwoBits (firstSlot && l) false)
  have inside : consumedPackedInner ha y=mid :=
    (unitRulerPackFields (consumedInnerPositive a ha) mid (rulerTwoBits l h)).1
  have outside : unitRulerBits y=rulerTwoBits l h :=
    (unitRulerPackFields (consumedInnerPositive a ha) mid (rulerTwoBits l h)).2
  obtain ⟨left,right⟩ := rulerTwoBitsRead l h
  have base : unitRulerOld ha mid=consumedPackedKeepB ha x :=
    (unitRulerPackFields ha (consumedPackedKeepB ha x) (rulerTwoBits (firstSlot && l) false)).1
  have origin : unitRulerBits mid=rulerTwoBits (firstSlot && l) false :=
    (unitRulerPackFields ha (consumedPackedKeepB ha x) (rulerTwoBits (firstSlot && l) false)).2
  refine ⟨?_,(congrArg rulerLowBit outside).trans left,(congrArg rulerHighBit outside).trans right,?_⟩
  · change unitRulerOld ha (consumedPackedInner ha y)=consumedPackedKeepB ha x
    rw [inside]
    exact base
  · change rulerLowBit (unitRulerBits (consumedPackedInner ha y))=(firstSlot && l)
    rw [inside,origin]
    exact (rulerTwoBitsRead (firstSlot && l) false).1


abbrev TexSelectedAllocatorFullA (r a : Nat) :=
  TexFixedSecondFullA r (UnitRulerB (ConsumedPackedB a))

def texSelectedAllocatorAOuter {r a : Nat}
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (TexSelectedAllocatorFullA r a)) : Fin 2×Fin 2×Fin r×Fin 4×Fin 4 :=
  let old:=stationarySlotOld (by decide : 0<2) w
  let header:=stationaryTaggedSlotOld hr old
  (stationarySlotPayload (by decide : 0<2) w,stationaryTaggedSlotLast old,
    stationaryTaggedSlotData hr old,texHeaderFlags hA header,unitRulerBits header)

def texSelectedAllocatorNavRead {r a : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (TexSelectedAllocatorFullA r a)) : Fin (ConsumedPackedB a) :=
  unitRulerOld hN (texFixedActualOriginalWidthRead hw ha hA hr w)

def texSelectedAllocatorNavReplace {r a : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (TexSelectedAllocatorFullA r a)) (v : Fin (ConsumedPackedB a)) : Fin (TexSelectedAllocatorFullA r a) :=
  let second:=texFixedSecondARead ha hA hr w
  let width:=texFixedActualOriginalWidthRead hw ha hA hr w
  let navPacked:=unitRulerPack hN v (unitRulerBits width)
  texFixedSecondAReplace ha hA hr w (unitRulerPack hw navPacked (unitRulerBits second))

theorem texSelectedAllocatorNavReplaceFields {r a : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (TexSelectedAllocatorFullA r a)) (v : Fin (ConsumedPackedB a)) :
    let z:=texSelectedAllocatorNavReplace hN hw ha hA hr w v
    let A:=texFixedActualOriginalWidthRead hw ha hA hr
    texSelectedAllocatorNavRead hN hw ha hA hr z=v ∧
    unitRulerBits (A z)=unitRulerBits (A w) ∧
    unitRulerBits (texFixedSecondARead ha hA hr z)=unitRulerBits (texFixedSecondARead ha hA hr w) ∧
    unitRulerBits (texPreparedChildRawA hA hr z)=unitRulerBits (texPreparedChildRawA hA hr w) ∧
    texSelectedAllocatorAOuter hA hr z=texSelectedAllocatorAOuter hA hr w := by
  intro z A
  let second:=texFixedSecondARead ha hA hr w
  let navPacked:=unitRulerPack hN v (unitRulerBits (A w))
  let next:=unitRulerPack hw navPacked (unitRulerBits second)
  have secondRead : texFixedSecondARead ha hA hr z=next :=
    texFixedSecondAReplaceRead ha hA hr w next
  have widthRead : A z=navPacked := by
    change unitRulerOld hw (texFixedSecondARead ha hA hr z)=navPacked
    rw [secondRead]
    exact (unitRulerPackFields hw navPacked (unitRulerBits second)).1
  have fields := texPreparedChildReplaceRawAFields hA hr w
    (unitRulerPack ha next (unitRulerBits (texPreparedChildRawA hA hr w)))
  have rawEq : texPreparedChildRawA hA hr z=unitRulerPack ha next (unitRulerBits (texPreparedChildRawA hA hr w)) :=
    fields.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · change unitRulerOld hN (A z)=v
    rw [widthRead]
    exact (unitRulerPackFields hN v (unitRulerBits (A w))).1
  · rw [widthRead]
    exact (unitRulerPackFields hN v (unitRulerBits (A w))).2
  · rw [secondRead]
    exact (unitRulerPackFields hw navPacked (unitRulerBits second)).2
  · rw [rawEq]
    exact (unitRulerPackFields ha next (unitRulerBits (texPreparedChildRawA hA hr w))).2
  · let old:=stationarySlotOld (by decide : 0<2) w
    let new:=stationarySlotOld (by decide : 0<2) z
    have p0 : stationarySlotPayload (by decide : 0<2) z=stationarySlotPayload (by decide : 0<2) w := fields.2.1
    have p1 : stationaryTaggedSlotLast new=stationaryTaggedSlotLast old := fields.2.2.1
    have p2 : stationaryTaggedSlotData hr new=stationaryTaggedSlotData hr old := fields.2.2.2.1
    have p3 : texHeaderFlags hA (stationaryTaggedSlotOld hr new)=texHeaderFlags hA (stationaryTaggedSlotOld hr old) :=
      fields.2.2.2.2.1
    have p4 : unitRulerBits (stationaryTaggedSlotOld hr new)=unitRulerBits (stationaryTaggedSlotOld hr old) :=
      fields.2.2.2.2.2
    change (stationarySlotPayload (by decide : 0<2) z,stationaryTaggedSlotLast new,
      stationaryTaggedSlotData hr new,texHeaderFlags hA (stationaryTaggedSlotOld hr new),unitRulerBits (stationaryTaggedSlotOld hr new))=
      (stationarySlotPayload (by decide : 0<2) w,stationaryTaggedSlotLast old,
      stationaryTaggedSlotData hr old,texHeaderFlags hA (stationaryTaggedSlotOld hr old),unitRulerBits (stationaryTaggedSlotOld hr old))
    rw [p0,p1,p2,p3,p4]

def texSelectedAllocatorNavPut {r a : Nat} (h0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (first : Bool) (w : Fin (TexSelectedAllocatorFullA r a)) (l h : Bool) : Fin (TexSelectedAllocatorFullA r a) :=
  texSelectedAllocatorNavReplace hN hw ha hA hr w
    (texSelectedAllocatorRawNavPut h0 first (texSelectedAllocatorNavRead hN hw ha hA hr w) l h)

theorem texSelectedAllocatorNavPutFields {r a : Nat} (h0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (first : Bool) (w : Fin (TexSelectedAllocatorFullA r a)) (l h : Bool) :
    let read:=texSelectedAllocatorNavRead hN hw ha hA hr
    let z:=texSelectedAllocatorNavPut h0 hN hw ha hA hr first w l h
    consumedPackedKeepB h0 (read z)=consumedPackedKeepB h0 (read w) ∧
    unitRulerBits (read z)=rulerTwoBits l h ∧
    texSelectedAllocatorRawOrigin h0 (read z)=(first && l) ∧
    unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr z)=unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr w) ∧
    unitRulerBits (texFixedSecondARead ha hA hr z)=unitRulerBits (texFixedSecondARead ha hA hr w) ∧
    unitRulerBits (texPreparedChildRawA hA hr z)=unitRulerBits (texPreparedChildRawA hA hr w) ∧
    texSelectedAllocatorAOuter hA hr z=texSelectedAllocatorAOuter hA hr w := by
  intro read z
  let raw:=texSelectedAllocatorRawNavPut h0 first (read w) l h
  obtain ⟨readBack,width,second,firstLong,outer⟩ := texSelectedAllocatorNavReplaceFields hN hw ha hA hr w raw
  have exactRead : read z=raw := readBack
  obtain ⟨body,low,high,origin⟩ := texSelectedAllocatorRawNavFields h0 first (read w) l h
  have eta : ∀ j : Fin 4, rulerTwoBits (rulerLowBit j) (rulerHighBit j)=j := by decide
  have bits : unitRulerBits raw=rulerTwoBits l h := by
    rw [←eta (unitRulerBits raw),low,high]
  refine ⟨?_,?_,?_,width,second,firstLong,outer⟩
  · rw [exactRead]; exact body
  · rw [exactRead]; exact bits
  · rw [exactRead]; exact origin

/-- Finite protected A decoder for the genuine allocator law. Only
the owned navigation pair and A1 scratch bit are omitted. -/
def texSelectedAllocatorProtectedA {r a : Nat} (h0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (TexSelectedAllocatorFullA r a)) : Fin (2*(2*(r*(4*(4*(4*(4*(4*a)))))))) :=
  let O:=texSelectedAllocatorAOuter hA hr w
  stationarySlotWord O.1 (stationarySlotWord O.2.1 (stationarySlotWord O.2.2.1
    (stationarySlotWord O.2.2.2.1 (stationarySlotWord O.2.2.2.2
      (stationarySlotWord (unitRulerBits (texPreparedChildRawA hA hr w))
        (stationarySlotWord (unitRulerBits (texFixedSecondARead ha hA hr w))
          (stationarySlotWord (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr w))
            (consumedPackedKeepB h0 (texSelectedAllocatorNavRead hN hw ha hA hr w)))))))))

theorem texSelectedAllocatorProtectedAPut {r a : Nat} (h0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (first : Bool) (w : Fin (TexSelectedAllocatorFullA r a)) (l h : Bool) :
    let A:=texSelectedAllocatorProtectedA h0 hN hw ha hA hr
    A (texSelectedAllocatorNavPut h0 hN hw ha hA hr first w l h)=A w := by
  intro A
  obtain ⟨data,_,_,width,second,long,outer⟩ := texSelectedAllocatorNavPutFields h0 hN hw ha hA hr first w l h
  unfold A texSelectedAllocatorProtectedA
  dsimp only
  rw [outer,long,second,width,data]

end TwoTapes.Physical.Preparation
