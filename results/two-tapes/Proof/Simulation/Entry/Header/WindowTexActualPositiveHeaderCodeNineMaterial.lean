module
public import WindowTexActualPositivePackedHeaderSixMaterial
public import WindowTexActualCodeOneVisitsExteriorMaterial
public import WindowTexActualMeasuredPhaseAppendMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual physical header and first-direct code1, in the original
nine-mode bank, with the guide lift's literal row equality. The
six-mode copy and the two-paid code writer are both actual runs. -/
theorem texActualPositiveHeaderCodeNineMaterial {a b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r) (low high : Fin a→Bool)
    (c : Configuration 2 a (r*UnitRulerB (TexChildHeaderAlphabet b))) (e : Nat) (pos : 0<e) (entry : c.state=0)
    (chart : ∀ i<e,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=e))
    (ownsA ownsB writeHeader writeOpcode : Int→Prop)
    (readA : ∀ i<e,ownsA (c.headA+Int.ofNat i))
    (writeB : ∀ i<e,ownsB (c.headB+Int.ofNat i) ∧ writeHeader (c.headB+Int.ofNat i))
    (park : ownsA c.headA) (atChild : ownsB c.headB)
    (atOpcode : ownsB (c.headB-1)) (codeLease : writeOpcode (c.headB-1)) :
    let H:=texChildHeaderPackedWriter hb
    let raw:=texActualPositiveHeaderSixMaterial hb low high
    let head:=packedBFieldLiftTable raw hr
    let op : Table 3 a (UnitRulerB (TexChildHeaderAlphabet b)):=texParentFirstDirectAuthor hr
    let T:=texOriginalFixedGuidePlaneOldTable gr (phaseSpliceTable head op (5:Fin 6) (0:Fin 3))
    let Q:=run T (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 4 c))
    let paid:=e+(e+e)+2
    let z:=Q paid
    (∀ t<paid,(Q t).state≠8) ∧ z.state=8 ∧ z.headA=c.headA ∧ z.headB=c.headB ∧ z.tapeA=c.tapeA ∧
    unitRulerBits (stationarySlotOld gr (z.tapeB (c.headB-1)))=texFirstDirectReturnCode ∧
    (∀ w,stationarySlotPayload gr (z.tapeB w)=stationarySlotPayload gr (c.tapeB w)) ∧
    (∀ w,texHeaderBody hb (unitRulerOld hr (stationarySlotOld gr (z.tapeB w)))=
      texHeaderBody hb (unitRulerOld hr (stationarySlotOld gr (c.tapeB w)))) ∧
    (∀ i<e,let w:=unitRulerOld hr (stationarySlotOld gr (z.tapeB (c.headB+Int.ofNat i)))
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
    (∀ w,w<c.headB-1→unitRulerOld hr (stationarySlotOld gr (z.tapeB w))=
      unitRulerOld hr (stationarySlotOld gr (c.tapeB w)) ∧
      unitRulerBits (stationarySlotOld gr (z.tapeB w))=unitRulerBits (stationarySlotOld gr (c.tapeB w))) ∧
    ∀ t≤paid,ownsA (Q t).headA ∧ ownsB (Q t).headB := by
  intro H raw head op T Q paid z
  let headLift:=texOriginalFixedGuidePlaneOldTable gr head
  let opLift:=texOriginalFixedGuidePlaneOldTable gr op
  let p:=e+(e+e)
  let X:=run headLift (phaseSpliceOldCfg 4 c)
  let x:=phaseSpliceView (0:Fin 3) (X p)
  let Y:=run opLift x
  obtain ⟨early,hit,ha,hb',heldA,body,exterior,marks,visits,tags,guide⟩ :=
    texActualPositivePackedHeaderSixMeasuredMaterial hb hr gr low high c e pos entry chart
      ownsA ownsB writeHeader readA writeB
  have xA : x.headA=c.headA := ha
  have xB : x.headB=c.headB := hb'
  obtain ⟨codeFirst,codeMode,codeA,codeB,codeTapeA,codeGuide,codeOld,codeTrue⟩ :=
    texOriginalFirstDirectCodeOneOnGuidePlane hr gr x rfl c.headB xB ownsA ownsB writeOpcode
      (xA.symm ▸ park) atChild atOpcode codeLease
  obtain ⟨codeVisits,codeExterior⟩:=texActualCodeOneVisitsExteriorMaterial hr gr x rfl c.headB xB
    ownsA ownsB writeOpcode (xA.symm ▸ park) atChild atOpcode codeLease
  have literal : T=phaseSpliceTable headLift opLift (5:Fin 6) (0:Fin 3) :=
    texActualGuideLiftSpliceMaterial gr head op 5 0
  have joined := texActualMeasuredPhaseAppendMaterial headLift opLift (phaseSpliceOldCfg 4 c)
    p 2 (by decide) 5 0 2 hit early ownsA ownsB visits codeFirst codeMode codeVisits
  rw [←literal] at joined
  change (∀ t<paid,(Q t).state≠8) ∧ z=phaseSpliceNewCfg 6 (Y 2) ∧ z.state=8 ∧
      (∀ t≤paid,ownsA (Q t).headA ∧ ownsB (Q t).headB) at joined
  obtain ⟨first,finish,done,allVisits⟩ := joined
  change (∀ w,unitRulerOld hr (stationarySlotOld gr ((Y 2).tapeB w))=
      unitRulerOld hr (stationarySlotOld gr (x.tapeB w))) at codeOld
  refine ⟨first,done,?_,?_,?_,?_,?_,?_,?_,?_,allVisits⟩
  · rw [finish]; exact codeA.trans xA
  · rw [finish]; exact codeB
  · rw [finish]; exact codeTapeA.trans heldA
  · rw [finish]; exact codeTrue
  · intro w
    rw [finish]
    exact (codeGuide 2 w).trans (guide p w)
  · intro w
    rw [finish]
    exact (congrArg (texHeaderBody hb) (codeOld w)).trans (body w)
  · intro i hi
    rw [finish]
    change H.token (unitRulerOld hr (stationarySlotOld gr ((Y 2).tapeB (c.headB+Int.ofNat i))))=true ∧
      H.first (unitRulerOld hr (stationarySlotOld gr ((Y 2).tapeB (c.headB+Int.ofNat i))))=decide (i=0) ∧
      H.last (unitRulerOld hr (stationarySlotOld gr ((Y 2).tapeB (c.headB+Int.ofNat i))))=decide (i+1=e)
    rw [codeOld]
    exact marks i hi
  · intro w hw
    rw [finish]
    have off (i : Nat) (_hi:i<e) : w≠c.headB+Int.ofNat i := by
      change w≠c.headB+(i:Int)
      omega
    exact ⟨(codeOld w).trans (exterior w off),
      (congrArg (fun x=>unitRulerBits (stationarySlotOld gr x)) (codeExterior w (by omega))).trans (tags p w)⟩

end TwoTapes.Physical.Preparation
