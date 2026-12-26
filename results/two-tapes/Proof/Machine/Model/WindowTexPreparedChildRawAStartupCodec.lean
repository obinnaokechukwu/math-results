module
public import WindowTexActualChildI1AndReturnFromPaidFirstDirect
public import WindowUnaryConsumedPackedCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal child A word: outer low marker, local last marker,
staging slot payload, and the shared A exponent-header fields. The
actual local ruler below them belongs to the child slot. No new
plane is added to start its unary counter. -/
abbrev TexPreparedChildA (r a : Nat) :=
  2*(2*(r*TexChildHeaderAlphabet (ConsumedPackedA a)))

def texPreparedChildRawA {a r : Nat} (hA : 0<ConsumedPackedA a) (hr : 0<r)
    (w : Fin (TexPreparedChildA r a)) : Fin (ConsumedPackedA a) :=
  texHeaderBody hA (stationaryTaggedSlotOld hr (stationarySlotOld (by decide : 0<2) w))

def texPreparedChildReplaceRawA {a r : Nat} (hA : 0<ConsumedPackedA a) (hr : 0<r)
    (w : Fin (TexPreparedChildA r a)) (v : Fin (ConsumedPackedA a)) : Fin (TexPreparedChildA r a) :=
  let inner := stationarySlotOld (by decide : 0<2) w
  stationarySlotWord (stationarySlotPayload (by decide : 0<2) w)
    (stationarySlotWord (stationaryTaggedSlotLast inner)
      (stationarySlotWord (stationaryTaggedSlotData hr inner)
        (texHeaderReplaceBody hA (stationaryTaggedSlotOld hr inner) v)))

/-- A replaced ruler cell has exactly its new raw word and retains
the whole outer marker/data/header projection of the original slot. -/
theorem texPreparedChildReplaceRawAFields {a r : Nat} (hA : 0<ConsumedPackedA a) (hr : 0<r)
    (w : Fin (TexPreparedChildA r a)) (v : Fin (ConsumedPackedA a)) :
    let before := stationarySlotOld (by decide : 0<2) w
    let x := texPreparedChildReplaceRawA hA hr w v
    let after := stationarySlotOld (by decide : 0<2) x
    texPreparedChildRawA hA hr x=v ∧
    stationarySlotPayload (by decide : 0<2) x=stationarySlotPayload (by decide : 0<2) w ∧
    stationaryTaggedSlotLast after=stationaryTaggedSlotLast before ∧
    stationaryTaggedSlotData hr after=stationaryTaggedSlotData hr before ∧
    texHeaderFlags hA (stationaryTaggedSlotOld hr after)=texHeaderFlags hA (stationaryTaggedSlotOld hr before) ∧
    unitRulerBits (stationaryTaggedSlotOld hr after)=unitRulerBits (stationaryTaggedSlotOld hr before) := by
  intro before x after
  let header := texHeaderReplaceBody hA (stationaryTaggedSlotOld hr before) v
  let record := stationarySlotWord (stationaryTaggedSlotData hr before) header
  have inner : after=stationarySlotWord (stationaryTaggedSlotLast before) record :=
    stationarySlotOld_word (by decide : 0<2) _ _
  have oldRecord : stationarySlotOld (by decide : 0<2) after=record := by
    rw [inner]
    exact stationarySlotOld_word (by decide : 0<2) _ _
  have oldHeader : stationaryTaggedSlotOld hr after=header := by
    change stationarySlotOld hr (stationarySlotOld (by decide : 0<2) after)=header
    rw [oldRecord]
    exact stationarySlotOld_word hr _ _
  have facts := texHeaderReplaceBodyFields hA (stationaryTaggedSlotOld hr before) v
  refine ⟨?_,stationarySlotPayload_word (by decide : 0<2) _ _,?_,?_,?_,?_⟩
  · change texHeaderBody hA (stationaryTaggedSlotOld hr after)=v
    rw [oldHeader]
    exact facts.1
  · rw [inner]
    exact stationarySlotPayload_word (by decide : 0<2) _ _
  · change stationarySlotPayload hr (stationarySlotOld (by decide : 0<2) after)=_
    rw [oldRecord]
    exact stationarySlotPayload_word hr _ _
  · rw [oldHeader]
    exact facts.2.1
  · rw [oldHeader]
    exact facts.2.2

/-- Adapt the real raw counter to the fixed child slot A ABI.
Its real singleton ruler writes the raw child ruler and preserves
all explicit outer slot/header fields. Does not provide the two
cross-tape banks or any read/write permission at another address. -/
def texPreparedAChildCountCodec {a b pa pb r : Nat} (hA : 0<ConsumedPackedA a) (hr : 0<r)
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb) :
    UnaryCountCodec (TexPreparedChildA r a) b pa pb where
  keepA w := raw.keepA (texPreparedChildRawA hA hr w)
  keepB := raw.keepB
  token := raw.token
  first := raw.first
  last := raw.last
  consumed := raw.consumed
  putCount := raw.putCount
  countRead := raw.countRead
  countKeep := raw.countKeep
  singleA w := texPreparedChildReplaceRawA hA hr w (raw.singleA (texPreparedChildRawA hA hr w))
  singleB := raw.singleB
  seedKeepA w :=
    (congrArg raw.keepA (texPreparedChildReplaceRawAFields hA hr w _).1).trans (raw.seedKeepA _)
  seedKeepB := raw.seedKeepB
  seedCount := raw.seedCount

end TwoTapes.Physical.Preparation
