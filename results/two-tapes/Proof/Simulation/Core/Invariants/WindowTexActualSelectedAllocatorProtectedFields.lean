module
public import WindowTexActualSelectedAllocatorAtArithmeticSeed

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texSelectedAllocatorSlotWordParts {p h : Nat} (hp : 0<p)
    {x y : Fin p} {u v : Fin h} (equal : stationarySlotWord x u=stationarySlotWord y v) :
    x=y ∧ u=v := by
  have a := congrArg (stationarySlotPayload hp) equal
  have b := congrArg (stationarySlotOld hp) equal
  rw [stationarySlotPayload_word,stationarySlotPayload_word] at a
  rw [stationarySlotOld_word,stationarySlotOld_word] at b
  exact ⟨a,b⟩

/-- The actual finite protected A word does not hide any required
ancestor field: each individual physical projection follows by
the genuine packed-word inverse, not an abstract decoding alias. -/
theorem texActualSelectedAllocatorProtectedAFields {r a : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (x y : Fin (TexSelectedAllocatorFullA r a))
    (held : texSelectedAllocatorProtectedA ha0 hN hw ha hA hr x=texSelectedAllocatorProtectedA ha0 hN hw ha hA hr y) :
    texSelectedAllocatorAOuter hA hr x=texSelectedAllocatorAOuter hA hr y ∧
    unitRulerBits (texPreparedChildRawA hA hr x)=unitRulerBits (texPreparedChildRawA hA hr y) ∧
    unitRulerBits (texFixedSecondARead ha hA hr x)=unitRulerBits (texFixedSecondARead ha hA hr y) ∧
    unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr x)=unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr y) ∧
    consumedPackedKeepB ha0 (texSelectedAllocatorNavRead hN hw ha hA hr x)=
      consumedPackedKeepB ha0 (texSelectedAllocatorNavRead hN hw ha hA hr y) := by
  unfold texSelectedAllocatorProtectedA at held
  dsimp only at held
  obtain ⟨o0,t0⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<2) held
  obtain ⟨o1,t1⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<2) t0
  obtain ⟨o2,t2⟩ := texSelectedAllocatorSlotWordParts hr t1
  obtain ⟨o3,t3⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<4) t2
  obtain ⟨o4,t4⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<4) t3
  obtain ⟨long,t5⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<4) t4
  obtain ⟨short,t6⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<4) t5
  obtain ⟨width,body⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<4) t6
  exact ⟨Prod.ext o0 (Prod.ext o1 (Prod.ext o2 (Prod.ext o3 o4))),long,short,width,body⟩

/-- Real packed B ancestor word, live second ruler and Bp remain
separate physical observations even when the owned counter digit
is modified. These are exact raw projections of the native selected
enriched lens. -/
theorem texActualSelectedAllocatorProtectedBFields {b p : Nat}
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (x y : Fin (TexFixedArithFullB p b))
    (held : (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret).oldWord x=
      (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret).oldWord y) :
    let hx:=unitRulerOld hret x
    let hy:=unitRulerOld hret y
    let sx:=texHeaderBody hbody hx
    let sy:=texHeaderBody hbody hy
    stationaryTaggedSlotLast sx=stationaryTaggedSlotLast sy ∧
    stationaryTaggedSlotData hp sx=stationaryTaggedSlotData hp sy ∧
    unitRulerBits (stationaryTaggedSlotOld hp sx)=unitRulerBits (stationaryTaggedSlotOld hp sy) ∧
    texHeaderFlags hbody hx=texHeaderFlags hbody hy ∧
    unitRulerBits hx=unitRulerBits hy ∧ unitRulerBits x=unitRulerBits y ∧
    consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret x)=
      consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret y) ∧
    unitRulerBits (texFixedSecondBRead hb hp hB hbody hret x)=unitRulerBits (texFixedSecondBRead hb hp hB hbody hret y) := by
  intro hx hy sx sy
  obtain ⟨xR,xA⟩:=texFixedAllocatorLensWithAncestorsReads h0 hc hb hp hB hbody hret x
  obtain ⟨yR,yA⟩:=texFixedAllocatorLensWithAncestorsReads h0 hc hb hp hB hbody hret y
  have body := congrArg (stationarySlotOld (by decide : 0<8)) held
  rw [xA,yA] at body
  unfold texFixedAllocatorBAncestor at body
  dsimp only at body
  obtain ⟨last,t0⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<2) body
  obtain ⟨data,t1⟩ := texSelectedAllocatorSlotWordParts hp t0
  obtain ⟨guide,t2⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<4) t1
  obtain ⟨flags,t3⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<4) t2
  obtain ⟨short,t4⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<4) t3
  obtain ⟨opcode,deep⟩ := texSelectedAllocatorSlotWordParts (by decide : 0<4) t4
  have old := congrArg (stationarySlotPayload (by decide : 0<8)) held
  rw [xR,yR] at old
  have ruler := congrArg (stationarySlotOld (by decide : 0<2)) old
  rw [(texFixedActualAllocatorDecodesBpAndSecondRuler h0 hc hb hp hB hbody hret x).2,
    (texFixedActualAllocatorDecodesBpAndSecondRuler h0 hc hb hp hB hbody hret y).2] at ruler
  exact ⟨last,data,guide,flags,short,opcode,deep,ruler⟩

end TwoTapes.Physical.Preparation
