module
public import WindowTexFixedArithBReserve

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Ancestor B fields protected during arithmetic and slot allocation:
whole original stationary data and its last/guide/header/opcode,
then the entire lower immutable body below the arithmetic digits.
The separately tracked live second ruler/Bp observation is added by
the concrete allocator lens below. -/
def texFixedAllocatorBAncestor {b p : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) : Fin (2*(p*(4*(4*(4*(4*(2*b))))))) :=
  let h := unitRulerOld hret w
  let s := texHeaderBody hbody h
  stationarySlotWord (stationaryTaggedSlotLast s)
    (stationarySlotWord (stationaryTaggedSlotData hp s)
      (stationarySlotWord (unitRulerBits (stationaryTaggedSlotOld hp s))
        (stationarySlotWord (texHeaderFlags hbody h)
          (stationarySlotWord (unitRulerBits h)
            (stationarySlotWord (unitRulerBits w)
              (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret w)))))))

theorem texFixedAllocatorBAncestorArithPut {b p : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) (digit : Bool) :
    let L := texFixedActualArithAllocatorLens h0 hc hb hp hB hbody hret
    let Q := texFixedAllocatorBAncestor h0 hc hb hp hB hbody hret
    Q (L.put w digit)=Q w := by
  intro L Q
  let raw := texDedicatedSlotCounterLens h0
  let P := texFixedArithBRead hc hb hp hB hbody hret
  let v := raw.put (P w) digit
  let out := texFixedArithBReplace hc hb hp hB hbody hret w v
  have physical : L.put w digit=out := rfl
  have exactReserve : P out=v :=
    (texFixedArithBReplaceReadAndHoldsRuler hc hb hp hB hbody hret w v).1
  have hasRaw : ∃ t : Fin (TexFixedArithRaw b),
      out=texPreparedChildReplaceRawB hB hp hbody hret w t := by
    unfold out texFixedArithBReplace texFixedSecondBReplace
    exact ⟨_,rfl⟩
  obtain ⟨next,actual⟩ := hasRaw
  obtain ⟨_,datum,last,guide,flags,short,opcode⟩ :=
    texPreparedChildReplaceRawBBankFields hB hp hbody hret w next
  have old := raw.oldPut (P w) digit
  rw [physical]
  unfold Q texFixedAllocatorBAncestor
  dsimp only
  have E1 : stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret out))=
      stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w)) := actual.symm ▸ last
  have E2 : stationaryTaggedSlotData hp (texHeaderBody hbody (unitRulerOld hret out))=
      stationaryTaggedSlotData hp (texHeaderBody hbody (unitRulerOld hret w)) := actual.symm ▸ datum
  have E3 : unitRulerBits (stationaryTaggedSlotOld hp (texHeaderBody hbody (unitRulerOld hret out)))=
      unitRulerBits (stationaryTaggedSlotOld hp (texHeaderBody hbody (unitRulerOld hret w))) := actual.symm ▸ guide
  have E4 : texHeaderFlags hbody (unitRulerOld hret out)=texHeaderFlags hbody (unitRulerOld hret w) := actual.symm ▸ flags
  have E5 : unitRulerBits (unitRulerOld hret out)=unitRulerBits (unitRulerOld hret w) := actual.symm ▸ short
  have E6 : unitRulerBits out=unitRulerBits w := actual.symm ▸ opcode
  have E7 : consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret out)=
      consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret w) := by
    change raw.oldWord (P out)=raw.oldWord (P w)
    rw [exactReserve]
    exact old
  rw [E1,E2,E3,E4,E5,E6,E7]

/-- Enrich the native counter lens invariant: operational digit/put
and delimiters unchanged, but oldWord carries full ancestor data AND
the actual Bp/short observation. All read/write rows are unchanged. -/
def texFixedAllocatorLensWithAncestors {b p : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    TexSlotCounterLens (TexFixedArithFullB p b) (8*(2*(p*(4*(4*(4*(4*(2*b)))))))) := by
  let L := texFixedActualArithAllocatorLens h0 hc hb hp hB hbody hret
  let Q := texFixedAllocatorBAncestor h0 hc hb hp hB hbody hret
  refine {
    digit := L.digit
    put := L.put
    lo := L.lo
    hi := L.hi
    oldWord := fun w => stationarySlotWord (L.oldWord w) (Q w)
    digitPut := L.digitPut
    loPut := L.loPut
    hiPut := L.hiPut
    oldPut := ?_ }
  intro w v
  rw [L.oldPut,show Q (L.put w v)=Q w from texFixedAllocatorBAncestorArithPut h0 hc hb hp hB hbody hret w v]

theorem texFixedAllocatorLensWithAncestorsReads {b p : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (w : Fin (TexFixedArithFullB p b)) :
    let L := texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret
    stationarySlotPayload (by decide : 0<8) (L.oldWord w)=
      (texFixedActualArithAllocatorLens h0 hc hb hp hB hbody hret).oldWord w ∧
    stationarySlotOld (by decide : 0<8) (L.oldWord w)=
      texFixedAllocatorBAncestor h0 hc hb hp hB hbody hret w := by
  intro L
  exact ⟨stationarySlotPayload_word (by decide : 0<8) _ _,
    stationarySlotOld_word (by decide : 0<8) _ _⟩

end TwoTapes.Physical.Preparation
