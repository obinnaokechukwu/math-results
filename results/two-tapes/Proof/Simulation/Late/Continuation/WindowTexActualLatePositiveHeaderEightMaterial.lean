module
public import WindowTexActualPositivePackedHeaderSixMaterial
public import WindowUnaryBHeaderExit
public import WindowTexActualMeasuredPhaseAppendMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual late positive header needs no new return-code write:
code3 was paid at Bc−1 before the child. Exactly the measured six-mode
header followed by the actual read-only e-step exit. -/
def texActualLatePositiveHeaderEightTableMaterial {a b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r) (low high : Fin a→Bool) :
    Table 8 a (r*UnitRulerB (TexChildHeaderAlphabet b)) :=
  let header := texOriginalFixedGuidePlaneOldTable gr (packedBFieldLiftTable (texActualPositiveHeaderSixMaterial hb low high) hr)
  let lastB := fun w : Fin (r*UnitRulerB (TexChildHeaderAlphabet b)) =>
    (texChildHeaderPackedWriter hb).last (unitRulerOld hr (stationarySlotOld gr w))
  phaseSpliceTable header (unaryBHeaderExitTable lastB) (5:Fin 6) (0:Fin 2)

theorem texActualLatePositiveHeaderEightMeasuredMaterial {a b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r) (low high : Fin a→Bool)
    (c : Configuration 2 a (r*UnitRulerB (TexChildHeaderAlphabet b))) (e : Nat) (pos : 0<e) (entry : c.state=0)
    (chart : ∀ i<e,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=e))
    (ownsA ownsB writeHeader : Int→Prop)
    (readA : ∀ i<e,ownsA (c.headA+Int.ofNat i))
    (writeB : ∀ i<e,ownsB (c.headB+Int.ofNat i) ∧ writeHeader (c.headB+Int.ofNat i))
    (park : ownsA c.headA) (corridor : ∀ i≤e,ownsB (c.headB+Int.ofNat i)) :
    let H := texChildHeaderPackedWriter hb
    let T := texActualLatePositiveHeaderEightTableMaterial hb hr gr low high
    let R := run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 c))
    let paid := e+(e+e)+e
    let z := R paid
    (∀ t<paid,(R t).state≠7) ∧ z.state=7 ∧ z.headA=c.headA ∧ z.headB=c.headB+Int.ofNat e ∧ z.tapeA=c.tapeA ∧
    (∀ w,stationarySlotPayload gr (z.tapeB w)=stationarySlotPayload gr (c.tapeB w)) ∧
    (∀ w,unitRulerBits (stationarySlotOld gr (z.tapeB w))=unitRulerBits (stationarySlotOld gr (c.tapeB w))) ∧
    (∀ w,texHeaderBody hb (unitRulerOld hr (stationarySlotOld gr (z.tapeB w)))=
      texHeaderBody hb (unitRulerOld hr (stationarySlotOld gr (c.tapeB w)))) ∧
    (∀ i<e,let w:=unitRulerOld hr (stationarySlotOld gr (z.tapeB (c.headB+Int.ofNat i)))
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
    (∀ w,(∀ i<e,w≠c.headB+Int.ofNat i) →
      unitRulerOld hr (stationarySlotOld gr (z.tapeB w))=
      unitRulerOld hr (stationarySlotOld gr (c.tapeB w))) ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro H T R paid z
  let head := texOriginalFixedGuidePlaneOldTable gr (packedBFieldLiftTable (texActualPositiveHeaderSixMaterial hb low high) hr)
  let p := e+(e+e)
  let X := run head (phaseSpliceOldCfg 4 c)
  let x := phaseSpliceView (0:Fin 2) (X p)
  let lastB := fun w : Fin (r*UnitRulerB (TexChildHeaderAlphabet b)) =>
    H.last (unitRulerOld hr (stationarySlotOld gr w))
  let exit : Table 2 a (r*UnitRulerB (TexChildHeaderAlphabet b)) := unaryBHeaderExitTable lastB
  let Y := run exit x
  obtain ⟨early,hit,ha,hb',heldA,body,exterior,marks,visits,code,guide⟩ :=
    texActualPositivePackedHeaderSixMeasuredMaterial hb hr gr low high c e pos entry chart ownsA ownsB writeHeader readA writeB
  have xA : x.headA=c.headA := ha
  have xB : x.headB=c.headB := hb'
  have exitChart (i : Nat) (hi : i<e) : lastB (x.tapeB (x.headB+Int.ofNat i))=decide (i+1=e) := by
    rw [xB]
    exact (marks i hi).2.2
  have exitRead (i : Nat) (hi : i≤e) : ownsB (x.headB+Int.ofNat i) := by rw [xB]; exact corridor i hi
  obtain ⟨frames,exitEarly,exitHit⟩:=unaryBHeaderExitMeasured lastB x e pos rfl exitChart ownsA ownsB
    (xA.symm ▸ park) exitRead
  have nextEarly (t : Nat) (ht : t<e) : (Y t).state≠1 := by
    have st : (Y t).state=0 := exitEarly t ht
    rw [st]
    decide
  have nextVisits (t : Nat) (ht : t≤e) : ownsA (Y t).headA ∧ ownsB (Y t).headB :=
    (frames t ht).2.2.2.2.2
  obtain ⟨first,finish,done,allVisits⟩:=texActualMeasuredPhaseAppendMaterial head exit
    (phaseSpliceOldCfg 4 c) p e pos 5 0 1 hit early
    ownsA ownsB visits nextEarly exitHit nextVisits
  have endEq : z=phaseSpliceNewCfg 6 (Y e) := finish
  obtain ⟨_,endA,endB,tapeA,tapeB,_,_⟩:=frames e le_rfl
  have sameB : z.tapeB=(X p).tapeB := by
    rw [endEq]
    exact tapeB
  refine ⟨first,done,?_,?_,?_,?_,?_,?_,?_,?_,allVisits⟩
  · rw [endEq]; exact endA.trans xA
  · rw [endEq]; exact endB.trans (congrArg (fun z=>z+Int.ofNat e) xB)
  · rw [endEq]; exact tapeA.trans heldA
  · intro w; rw [sameB]; exact guide p w
  · intro w; rw [sameB]; exact code p w
  · intro w; rw [sameB]; exact body w
  · intro i hi; rw [sameB]; exact marks i hi
  · intro w away; rw [sameB]; exact exterior w away

end TwoTapes.Physical.Preparation
