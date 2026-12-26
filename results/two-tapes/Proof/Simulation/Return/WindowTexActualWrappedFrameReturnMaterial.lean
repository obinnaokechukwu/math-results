module
public import WindowTexUnitSplitOriginalControl

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The literal wrapped physical configuration of the unit-split
machine, with its actual virtual control, source cursor and latch.
This is precisely the wrapper of the original recursive receipt. -/
def texActualNonrootPhysicalWrap {q u v a b k g : Nat}
    (c : Configuration q a b) (ctrl : Fin v) (ord co cur : Nat)
    (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)) :=
  ⟨texTwoTapeOriginalConfig c (.working (.inl (c.state,ctrl))) ord co,cur,lat⟩

/-- The original Appendix A same-frame returned control and exact
two physical homes, expressed on the real wrapped Work state. Descendant
returns at different homes do not satisfy this observation. The virtual
bank value is the actual reached value and is not fixed or postulated.
This is a new explicit physical observation, not an assertion of identity
with any unavailable historical declaration. -/
def TexActualWrappedFrameAtReturned {q u v a b k g : Nat}
    (returned : Fin q) (A1 Bp : Int)
    (z : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))) : Prop :=
  (∃ virt : Fin v,z.work.header.control=.working (.inl (returned,virt))) ∧
  z.work.header.heads 0=A1 ∧ z.work.header.heads 1=Bp

/-- At an actual wrapped physical configuration this observation is
exactly the ordinary returned state and two actual head coordinates.
No tape or logical information is omitted from the carrier itself;
this lemma merely characterizes which physical frame has returned. -/
theorem texActualWrappedFrameAtReturned_iff {q u v a b k g : Nat}
    (returned : Fin q) (A1 Bp : Int) (c : Configuration q a b)
    (ctrl : Fin v) (ord co cur : Nat)
    (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    TexActualWrappedFrameAtReturned returned A1 Bp
      (texActualNonrootPhysicalWrap (u:=u) c ctrl ord co cur lat) ↔
      c.state=returned ∧ c.headA=A1 ∧ c.headB=Bp := by
  constructor
  · rintro ⟨⟨other,h⟩,ha,hb⟩
    change (.working (.inl (c.state,ctrl)) : OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))=
      .working (.inl (returned,other)) at h
    have e := OriginalPaperPreDriverPhase.working.inj h
    have pair := Sum.inl.inj e
    have state : c.state=returned := congrArg Prod.fst pair
    exact ⟨state,ha,hb⟩
  · rintro ⟨state,ha,hb⟩
    refine ⟨⟨ctrl,?_⟩,ha,hb⟩
    change (.working (.inl (c.state,ctrl)) : OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))=
      .working (.inl (returned,ctrl))
    rw [state]

end TwoTapes.Physical.Preparation
