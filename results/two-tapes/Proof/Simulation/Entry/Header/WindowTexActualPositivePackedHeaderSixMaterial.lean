module
public import WindowTexActualPositiveHeaderSixMaterial
public import WindowUnaryBFieldProtectedLift
public import WindowTexOriginalFixedGuidePlaneOldRun

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Lift the genuine six-mode header author through the original
independent return digit and fixed outer record guide. Every tick
projects into the already measured raw positive header run. -/
theorem texActualPositivePackedHeaderSixMeasuredMaterial {a b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r) (low high : Fin a→Bool)
    (c : Configuration 2 a (r*UnitRulerB (TexChildHeaderAlphabet b))) (e : Nat) (pos : 0<e) (entry : c.state=0)
    (chart : ∀ i<e,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=e))
    (ownsA ownsB writeHeader : Int→Prop)
    (readA : ∀ i<e,ownsA (c.headA+Int.ofNat i))
    (writeB : ∀ i<e,ownsB (c.headB+Int.ofNat i) ∧ writeHeader (c.headB+Int.ofNat i)) :
    let H:=texChildHeaderPackedWriter hb
    let raw:=texActualPositiveHeaderSixMaterial hb low high
    let lifted:=packedBFieldLiftTable raw hr
    let T:=texOriginalFixedGuidePlaneOldTable gr lifted
    let R:=run T (phaseSpliceOldCfg 4 c)
    let final:=R (e+(e+e))
    (∀ t<e+(e+e),(R t).state≠5) ∧ final.state=5 ∧
    final.headA=c.headA ∧ final.headB=c.headB ∧ final.tapeA=c.tapeA ∧
    (∀ z,texHeaderBody hb (unitRulerOld hr (stationarySlotOld gr (final.tapeB z)))=
      texHeaderBody hb (unitRulerOld hr (stationarySlotOld gr (c.tapeB z)))) ∧
    (∀ z,(∀ i<e,z≠c.headB+Int.ofNat i)→
      unitRulerOld hr (stationarySlotOld gr (final.tapeB z))=
      unitRulerOld hr (stationarySlotOld gr (c.tapeB z))) ∧
    (∀ i<e,let w:=unitRulerOld hr (stationarySlotOld gr (final.tapeB (c.headB+Int.ofNat i)))
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
    (∀ t≤e+(e+e),ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t z,unitRulerBits (stationarySlotOld gr ((R t).tapeB z))=
      unitRulerBits (stationarySlotOld gr (c.tapeB z))) ∧
    ∀ t z,stationarySlotPayload gr ((R t).tapeB z)=stationarySlotPayload gr (c.tapeB z) := by
  intro H raw lifted T R final
  let middle:=texOriginalFixedGuidePlaneOldProject gr c
  let base:=packedBFieldProject hr middle
  let U:=run raw (phaseSpliceOldCfg 4 base)
  let V:=run lifted (phaseSpliceOldCfg 4 middle)
  have outer (t : Nat) : texOriginalFixedGuidePlaneOldProject gr (R t)=V t :=
    (texOriginalFixedGuidePlaneOldRun gr lifted (phaseSpliceOldCfg 4 c) t).1
  have inner (t : Nat) : packedBFieldProject hr (V t)=U t :=
    packedBFieldLiftRun raw hr (phaseSpliceOldCfg 4 middle) t
  have project (t : Nat) : packedBFieldProject hr (texOriginalFixedGuidePlaneOldProject gr (R t))=U t :=
    (congrArg (packedBFieldProject hr) (outer t)).trans (inner t)
  have word (t : Nat) (z : Int) : unitRulerOld hr (stationarySlotOld gr ((R t).tapeB z))=(U t).tapeB z :=
    congrArg (fun x=>x.tapeB z) (project t)
  obtain ⟨first,done,headA,headB,tapeA,body,exterior,marks,visits⟩ :=
    texActualPositiveHeaderSixMeasuredMaterial hb low high base e pos entry chart ownsA ownsB writeHeader readA writeB
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    exact first t ht ((congrArg Configuration.state (project t)).symm.trans bad)
  · exact (congrArg Configuration.state (project (e+(e+e)))).trans done
  · exact (congrArg Configuration.headA (project (e+(e+e)))).trans headA
  · exact (congrArg Configuration.headB (project (e+(e+e)))).trans headB
  · exact (congrArg Configuration.tapeA (project (e+(e+e)))).trans tapeA
  · intro z
    change texHeaderBody hb (unitRulerOld hr (stationarySlotOld gr ((R (e+(e+e))).tapeB z)))=_
    rw [word]
    exact body z
  · intro z hz
    change unitRulerOld hr (stationarySlotOld gr ((R (e+(e+e))).tapeB z))=_
    rw [word]
    exact exterior z hz
  · intro i hi
    change H.token (unitRulerOld hr (stationarySlotOld gr ((R (e+(e+e))).tapeB (c.headB+Int.ofNat i))))=true ∧
      H.first (unitRulerOld hr (stationarySlotOld gr ((R (e+(e+e))).tapeB (c.headB+Int.ofNat i))))=decide (i=0) ∧
      H.last (unitRulerOld hr (stationarySlotOld gr ((R (e+(e+e))).tapeB (c.headB+Int.ofNat i))))=decide (i+1=e)
    rw [word]
    exact marks i hi
  · intro t ht
    have a : (R t).headA=(U t).headA := congrArg Configuration.headA (project t)
    have b : (R t).headB=(U t).headB := congrArg Configuration.headB (project t)
    rw [a,b]
    exact visits t ht
  · intro t z
    have w : stationarySlotOld gr ((R t).tapeB z)=(V t).tapeB z :=
      congrArg (fun x=>x.tapeB z) (outer t)
    rw [w]
    exact packedBFieldLiftTags raw hr (phaseSpliceOldCfg 4 middle) t z
  · intro t z
    exact (texOriginalFixedGuidePlaneOldRun gr lifted (phaseSpliceOldCfg 4 c) t).2 z

end TwoTapes.Physical.Preparation
