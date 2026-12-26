module
public import WindowTexActualSelectedFrameI1RawColumnsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual paid child return and two caller rows preserve the
original header observers. The native selected codec factors them
through the exact original packed token/first/last digits, so
the actual reached code3 readback input gets the real raw header
from the authored entrance, not an independent future chart. -/
theorem texActualLatePositivePostChildHeaderMaterial {Q a b r p pa pb h k g:Nat}
    (hA:0<ConsumedPackedA a) (hrA:0<r) (hb:0<b) (hp:0<p)
    (hd:0<2*(p*(UnitRulerB b))) (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<h)
    (raw:UnaryCountCodec (ConsumedPackedA a) b pa pb) (E:Fin p≃(Fin k→Fin g×Bool)) (kp:0<k)
    (S:Table Q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (station childFinish:Configuration Q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (prePaid e:Nat) (Bc:Int) :
    let gr:=texEpochRecordGuidePos hg
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let child:=run S station prePaid
    let before:=run S childFinish 2
    (∀ i<e,let w:=unitRulerOld hr (stationarySlotOld gr (child.tapeB (Bc+Int.ofNat i)));
      (texChildHeaderPackedWriter hd).token w=true ∧
      (texChildHeaderPackedWriter hd).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hd).last w=decide (i+1=e)) →
    (∀ i<e,let y:=before.tapeB (Bc+Int.ofNat i);
      let x:=child.tapeB (Bc+Int.ofNat i);
      (U.token (U.keepB y),U.first (U.keepB y),U.last (U.keepB y))=
      (U.token (U.keepB x),U.first (U.keepB x),U.last (U.keepB x))) →
    (∀ i<e,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld gr (before.tapeB (Bc+Int.ofNat i))))=decide (i+1=e)) ∧
    (∀ i<e,(texChildHeaderPackedWriter hd).first (unitRulerOld hr
      (stationarySlotOld gr (before.tapeB (Bc+Int.ofNat i))))=decide (i=0)) ∧
    ∀ i<e,(texChildHeaderPackedWriter hd).token (unitRulerOld hr
      (stationarySlotOld gr (before.tapeB (Bc+Int.ofNat i))))=true := by
  intro gr base U child before authored preserved
  let j:Fin k:=⟨0,kp⟩
  have bits (i:Nat)(hi:i<e):
      let w:=unitRulerOld hr (stationarySlotOld gr (before.tapeB (Bc+Int.ofNat i)))
      (texChildHeaderPackedWriter hd).token w=true ∧
      (texChildHeaderPackedWriter hd).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hd).last w=decide (i+1=e) := by
    let old:=child.tapeB (Bc+Int.ofNat i)
    let now:=before.tapeB (Bc+Int.ofNat i)
    have oldFields:=texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E old j
    have newFields:=texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E now j
    have eq:=preserved i hi
    have tEq:U.token (U.keepB now)=U.token (U.keepB old):=congrArg Prod.fst eq
    have lEq:U.first (U.keepB now)=U.first (U.keepB old):=congrArg (fun v=>v.2.1) eq
    have hEq:U.last (U.keepB now)=U.last (U.keepB old):=congrArg (fun v=>v.2.2) eq
    exact ⟨newFields.2.2.1.symm.trans (tEq.trans (oldFields.2.2.1.trans (authored i hi).1)),
      newFields.2.2.2.1.symm.trans (lEq.trans (oldFields.2.2.2.1.trans (authored i hi).2.1)),
      newFields.2.2.2.2.symm.trans (hEq.trans (oldFields.2.2.2.2.trans (authored i hi).2.2))⟩
  exact ⟨fun i hi=>(bits i hi).2.2,fun i hi=>(bits i hi).2.1,fun i hi=>(bits i hi).1⟩

end TwoTapes.Physical.Preparation
