module
public import WindowTexActualBpIngressProtectedFieldsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The dedicated Bp author preserves the three genuine old first
short-shelf flags. Transport their actual pre-Bp chart using the
native full protected tuple, never the unrelated original header. -/
theorem texActualSelectedBpIngressShortShelfChartMaterial {p b g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (before after : Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (held : ∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (after z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (before z))
    (Bp : Int) (e : Nat) :
    let shelf:=texFixedSecondFirstShortShelf hb hp hB hd hr
    let gr:=texEpochRecordGuidePos hg
    (∀ i<e,let w:=shelf (stationarySlotOld gr (before (Bp+Int.ofNat i)))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) →
    ∀ i<e,let w:=shelf (stationarySlotOld gr (after (Bp+Int.ofNat i)))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e) := by
  intro shelf gr chart i hi
  let x:=shelf (stationarySlotOld gr (after (Bp+Int.ofNat i)))
  let y:=shelf (stationarySlotOld gr (before (Bp+Int.ofNat i)))
  have fields:=congrArg (fun t=>t.2.2.1) (held (Bp+Int.ofNat i))
  change (unaryShortShelfActive hb x,unaryShortShelfFirst x,unaryShortShelfLast x)=
    (unaryShortShelfActive hb y,unaryShortShelfFirst y,unaryShortShelfLast y) at fields
  obtain ⟨live,first,last⟩:=chart i hi
  exact ⟨(congrArg Prod.fst fields).trans live,
    (congrArg (fun t=>t.2.1) fields).trans first,
    (congrArg (fun t=>t.2.2) fields).trans last⟩

end TwoTapes.Physical.Preparation
