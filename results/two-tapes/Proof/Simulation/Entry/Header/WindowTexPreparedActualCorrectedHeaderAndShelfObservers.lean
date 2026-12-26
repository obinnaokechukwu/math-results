module
public import WindowTexPreparedBankCountView
public import WindowTexPreparedInnerShortCopyFields
public import WindowTexFixedActualSecondCountCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original prepared count-header last bit is the literal original
native packed header flag. The return opcode and raw consumed field
are distinct; no assumption about current short-ruler last flag. -/
theorem texPreparedBankCountLastIsPhysical {a b r p pa pb : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb)
    (w : Fin (TexPreparedChildB p b)) :
    let U := texPreparedBankCountCodec hA hr hb hp hbody hret raw
    U.last (U.keepB w)=(texChildHeaderPackedWriter hbody).last (unitRulerOld hret w) := by
  intro U
  let V := texNestedChildCountCodec (texPreparedAChildCountCodec hA hr raw) hb hp
  let t := unitRulerOld hret w
  change rulerHighBit (texHeaderFlags (texHeaderCountViewPositive V hbody) (texHeaderCountView V hbody t))=
    rulerHighBit (texHeaderFlags hbody t)
  exact congrArg rulerHighBit (texHeaderCountViewFields V hbody t).2.1

/-- The actual original measured first short field and the true
second counter's selected header read are literally the same physical
shelf layer. All positivity witnesses are proofs only. -/
theorem texPreparedShortObserversAreActualSecondShelf {a b r p : Nat}
    (ha : 0<a) (hA : 0<ConsumedPackedA a) (hr : 0<r)
    (hb : 0<ConsumedPackedB b) (hs : 0<UnaryShortShelfB (ConsumedPackedB b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) :
    let S := texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
    let Q := texFixedSecondFirstShortShelf hb hp hB hbody hret
    S.live w=unaryShortShelfActive hb (Q w) ∧
    S.first w=unaryShortShelfFirst (Q w) ∧ S.last w=unaryShortShelfLast (Q w) :=
  ⟨rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
