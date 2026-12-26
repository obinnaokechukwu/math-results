module
public import WindowTexPreparedInnerShortShelfLens
public import WindowUnaryLiteralShortCopy

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The count header's actual view ignores raw shelf content, but
retains the authored payload, flags and token separately. -/
theorem texPreparedBankKeepHeaderOnRawReplace
    {a b r p pa pb : Nat} (hA : 0<ConsumedPackedA a) (hr : 0<r)
    (hB : 0<b) (hp : 0<p) (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb)
    (w : Fin (TexPreparedChildB p b)) (next : Fin b) :
    let U := texPreparedBankCountCodec hA hr hB hp hbody hret raw
    U.keepB (texPreparedChildReplaceRawB hB hp hbody hret w next)=U.keepB w := by
  intro U
  let v := texPreparedChildReplaceRawB hB hp hbody hret w next
  obtain ⟨_,data,_,_,flags,token,_⟩ := texPreparedChildReplaceRawBBankFields hB hp hbody hret w next
  change texHeaderCountView _ hbody (unitRulerOld hret v)=
    texHeaderCountView _ hbody (unitRulerOld hret w)
  unfold texHeaderCountView
  change unitRulerPack _ (unitRulerPack _
      (stationaryTaggedSlotData hp (texHeaderBody hbody (unitRulerOld hret v)))
      (texHeaderFlags hbody (unitRulerOld hret v))) (unitRulerBits (unitRulerOld hret v)) =
    unitRulerPack _ (unitRulerPack _
      (stationaryTaggedSlotData hp (texHeaderBody hbody (unitRulerOld hret w)))
      (texHeaderFlags hbody (unitRulerOld hret w))) (unitRulerBits (unitRulerOld hret w))
  rw [data,flags,token]

/-- Instantiate the exact existing two-pass short author with the
already allocated shelf. Its kept projection is the actual numeric
parent return instruction, not the newly written short shelf. -/
def texPreparedChildInnerShortCopyFields {a d r p : Nat}
    (ha : 0<a) (hA : 0<ConsumedPackedA a) (hr : 0<r)
    (hd : 0<d) (hs : 0<UnaryShortShelfB d) (hb : 0<UnitRulerB (UnaryShortShelfB d))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d))))))) :
    let raw := packedUnaryCount a (UnitRulerB (UnaryShortShelfB d)) ha hb (fun _ => false) (fun _ => false) (fun _ => false)
    LiteralShortCopyFields (p := 4) (texPreparedBankCountCodec hA hr hB hp hbody hret raw) := by
  intro raw
  let B := TexPreparedChildB p (ConsumedPackedB (UnitRulerB (UnaryShortShelfB d)))
  let shelf (w : Fin B) := unitRulerOld hs (consumedPackedKeepB hb (texPreparedChildRawB hB hp hbody hret w))
  let write := texPreparedChildPutInnerShortShelf hd hs hb hB hp hbody hret
  refine {
    live := fun w => unaryShortShelfActive hd (shelf w)
    first := fun w => unaryShortShelfFirst (shelf w)
    last := fun w => unaryShortShelfLast (shelf w)
    keep := unitRulerBits
    put := write
    wroteLive := ?_
    wroteFirst := ?_
    wroteLast := ?_
    holdsHeader := ?_
    holdsCount := ?_
    holdsKeep := ?_ }
  · intro w live first last
    have chart := texPreparedChildPutInnerShortShelfFields hd hs hb hB hp hbody hret w live first last
    exact (congrArg (unaryShortShelfActive hd) chart.1).trans (unaryShortShelfStampFields hd (shelf w) live first last).2.1
  · intro w live first last
    have chart := texPreparedChildPutInnerShortShelfFields hd hs hb hB hp hbody hret w live first last
    exact (congrArg unaryShortShelfFirst chart.1).trans (unaryShortShelfStampFields hd (shelf w) live first last).2.2.1
  · intro w live first last
    have chart := texPreparedChildPutInnerShortShelfFields hd hs hb hB hp hbody hret w live first last
    exact (congrArg unaryShortShelfLast chart.1).trans (unaryShortShelfStampFields hd (shelf w) live first last).2.2.2.1
  · intro w live first last
    dsimp only [write,texPreparedChildPutInnerShortShelf]
    exact texPreparedBankKeepHeaderOnRawReplace hA hr hB hp hbody hret raw w _
  · intro w live first last
    exact (texPreparedChildPutInnerShortShelfFields hd hs hb hB hp hbody hret w live first last).2.2.1
  · intro w live first last
    exact (texPreparedChildPutInnerShortShelfFields hd hs hb hB hp hbody hret w live first last).2.2.2.2

end TwoTapes.Physical.Preparation
