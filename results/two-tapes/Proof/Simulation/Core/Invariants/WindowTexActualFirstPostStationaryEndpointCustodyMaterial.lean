module
public import WindowTexActualSharedUnitSelectedEndpointObserverMaterial
public import WindowTexActualSharedUnitRawSetterMaterial
public import WindowTexActualInitialLaneInvariantMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original selected deep B and independently stored RecordEnd
factor through the actual shared stationary observer: the changed
logical tuple and guide digit are not part of that protected field. -/
theorem texActualSelectedEndpointFromSharedStationaryObserverMaterial
    {a p b r:Nat}(hp:0<p)(b0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<r)
    (x y:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (held:(texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) x).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) y).2) :
    texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg (some (.inr x))=
      texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg (some (.inr y)) :=by
  let gr:=texEpochRecordGuidePos hg
  have oldEq:stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr x))))=
      stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr y)))):=
    congrArg Prod.fst held
  have endEq:stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr x))))=
      stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr y)))):=
    congrArg (fun d=>d.2.1) held
  have rawEq:texPreparedChildRawB hB hp hd hr (stationarySlotOld gr x)=
      texPreparedChildRawB hB hp hd hr (stationarySlotOld gr y):=by
    unfold texPreparedChildRawB texNestedGuideBody texHeaderBody
    rw [oldEq]
  have deepEq:texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr x)=
      texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr y):=by
    unfold texFixedArithBRead texFixedSecondBRead
    rw [rawEq]
  unfold texActualSelectedStationaryEndpointObserveMaterial
  dsimp only
  rw [deepEq,endEq]

/-- Exact original stationary endpoint custody after actual first
cue79, complete all-lane bank (including the final ten launch), and
first ready/decision. The cue changes a logical tuple but holds the
native stationary observer; all lanes hold the parent raw body;
the paid first counter write is outside the stationary interval.
The input reset chart is the actual retained parent station from
the already acquired child, not a virtual-field inference. -/
theorem texActualFirstPostStationaryEndpointCustodyMaterial
    {a p b r q:Nat}(hp:0<p)(b0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<r)
    (parent reset cue ready out:Configuration q a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (Dp ALo:Int) (L:Nat) (v:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (separate:Dp+Int.ofNat (4*L)<ALo) :
    let observe:=texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg
    let gr:=texEpochRecordGuidePos hg
    (∀i≤4*L,observe (some (.inr (reset.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (parent.tapeB (Dp+Int.ofNat i))))) →
    (∀z,(texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (cue.tapeB z)).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (reset.tapeB z)).2) →
    (∀i≤4*L,stationarySlotOld gr (ready.tapeB (Dp+Int.ofNat i))=stationarySlotOld gr (cue.tapeB (Dp+Int.ofNat i))) →
    (∀i≤4*L,texEpochRecordLeftRead hg (ready.tapeB (Dp+Int.ofNat i))=decide (i=0)) →
    out.tapeB=overwrite ready.tapeB ALo v →
    (∀i≤4*L,observe (some (.inr (out.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (parent.tapeB (Dp+Int.ofNat i))))) ∧
    (∀i≤4*L,texEpochRecordLeftRead hg (out.tapeB (Dp+Int.ofNat i))=decide (i=0)) :=by
  intro observe gr resetHeld cueHeld laneHeld leftHeld tailHeld
  have tail (i:Nat)(hi:i≤4*L):out.tapeB (Dp+Int.ofNat i)=ready.tapeB (Dp+Int.ofNat i):=by
    have less:Dp+Int.ofNat i<ALo:=(Int.add_le_add_left (Int.ofNat_le.mpr hi) _).trans_lt separate
    rw [tailHeld]
    simp only [overwrite,ite_eq_right (ne_of_lt less)]
  refine ⟨?_,?_⟩
  · intro i hi
    let z:=Dp+Int.ofNat i
    have lane:observe (some (.inr (ready.tapeB z)))=observe (some (.inr (cue.tapeB z))):=by
      unfold observe texActualSelectedStationaryEndpointObserveMaterial
      dsimp only
      rw [laneHeld i hi]
    have cueEq:=texActualSelectedEndpointFromSharedStationaryObserverMaterial (a:=a) hp b0 hc hb hB hd hh hr hg
      (cue.tapeB z) (reset.tapeB z) (cueHeld z)
    rw [tail i hi]
    exact lane.trans (cueEq.trans (resetHeld i hi))
  · intro i hi
    rw [tail i hi]
    exact leftHeld i hi

end TwoTapes.Physical.Preparation
