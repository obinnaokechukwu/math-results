module
public import WindowTexParentFirstDirectReturnAuthor
public import WindowTexOriginalFixedGuidePlaneOldRun
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original first direct two-tick code1 author, independently
of positive or zero exponent. Lift the actual old row through the
already fixed guide plane. Whole old header payload and all outer
guide fields are preserved. -/
theorem texOriginalFirstDirectCodeOneOnGuidePlane {a b r : Nat}
    (hb : 0<b) (gr : 0<r)
    (c : Configuration 3 a (r*UnitRulerB b)) (entry : c.state=0)
    (Bc : Int) (atB : c.headB=Bc)
    (ownsA ownsB writeOpcode : Int→Prop)
    (owner : ownsA c.headA) (atChild : ownsB Bc) (atOpcode : ownsB (Bc-1))
    (opcodeLease : writeOpcode (Bc-1)) :
    let raw : Table 3 a (UnitRulerB b):=texParentFirstDirectAuthor hb
    let T:=texOriginalFixedGuidePlaneOldTable gr raw
    let R:=run T c
    let out:=R 2
    (∀ t<2,(R t).state≠2) ∧ out.state=2 ∧ out.headA=c.headA ∧ out.headB=Bc ∧
    out.tapeA=c.tapeA ∧
    (∀ t w,stationarySlotPayload gr ((R t).tapeB w)=stationarySlotPayload gr (c.tapeB w)) ∧
    (∀ w,unitRulerOld hb (stationarySlotOld gr (out.tapeB w))=
      unitRulerOld hb (stationarySlotOld gr (c.tapeB w))) ∧
    unitRulerBits (stationarySlotOld gr (out.tapeB (Bc-1)))=texFirstDirectReturnCode := by
  intro raw T R out
  let base:=texOriginalFixedGuidePlaneOldProject gr c
  let oldRun:=run raw base
  obtain ⟨q1,_,_,_,_,_,q2,qa,qb,wa,_,below,_,op⟩:=
    texParentFirstDirectAuthorMeasured hb base Bc entry atB ownsA ownsB writeOpcode owner atChild atOpcode opcodeLease
  have projects (t : Nat) : texOriginalFixedGuidePlaneOldProject gr (R t)=oldRun t :=
    (texOriginalFixedGuidePlaneOldRun gr raw c t).1
  have word (t : Nat) (z : Int) : stationarySlotOld gr ((R t).tapeB z)=(oldRun t).tapeB z :=
    congrArg (fun v=>v.tapeB z) (projects t)
  have final:=projects 2
  refine ⟨?_,(congrArg Configuration.state final).trans q2,(congrArg Configuration.headA final).trans qa,
    (congrArg Configuration.headB final).trans qb,(congrArg Configuration.tapeA final).trans wa,?_,?_,?_⟩
  · intro t ht bad
    have either:t=0 ∨ t=1 := by omega
    rcases either with h|h
    · subst t
      change c.state=2 at bad
      rw [entry] at bad
      exact (by decide : (0:Fin 3)≠2) bad
    · subst t
      have h : (R 1).state=1 := (congrArg Configuration.state (projects 1)).trans q1
      rw [h] at bad
      exact (by decide : (1:Fin 3)≠2) bad
  · intro t w
    exact (texOriginalFixedGuidePlaneOldRun gr raw c t).2 w
  · intro w
    change unitRulerOld hb (stationarySlotOld gr ((R 2).tapeB w))=_
    rw [word]
    exact below w
  · change unitRulerBits (stationarySlotOld gr ((R 2).tapeB (Bc-1)))=_
    rw [word]
    exact op

end TwoTapes.Physical.Preparation
