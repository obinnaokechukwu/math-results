module
public import WindowTexOriginalFixedGuidePlaneOldRun
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual additional endpoint digit outside the selected raw A word:
the original raw row is read, its actual write is repacked under
the unchanged endpoint digit at precisely the same address. -/
def texActualSelectedOuterAOldTable {q a b : Nat} (T : Table q a b) : Table q (2*a) b :=
  fun mode x y =>
    let row:=T mode (stationarySlotOld (by decide : 0<2) x) y
    ⟨row.state,stationarySlotWord (stationarySlotPayload (by decide : 0<2) x) row.writeA,
      row.writeB,row.moveA,row.moveB⟩

def texActualSelectedOuterAOldProject {q a b : Nat} (x : Configuration q (2*a) b) : Configuration q a b :=
  ⟨x.state,(fun z=>stationarySlotOld (by decide : 0<2) (x.tapeA z)),x.tapeB,x.headA,x.headB⟩

private theorem texActualSelectedOuterAWrite {a : Nat} (t : Int→Fin (2*a)) (z : Int) (w : Fin a) :
    (fun u=>stationarySlotOld (by decide : 0<2)
      (overwrite t z (stationarySlotWord (stationarySlotPayload (by decide : 0<2) (t z)) w) u))=
    overwrite (fun u=>stationarySlotOld (by decide : 0<2) (t u)) z w := by
  funext u
  by_cases eq : u=z
  · subst u
    simp only [overwrite]
    exact stationarySlotOld_word (by decide : 0<2) _ _
  · simp only [overwrite,ite_eq_right eq]

theorem texActualSelectedOuterAOldStep {q a b : Nat} (T : Table q a b) (x : Configuration q (2*a) b) :
    texActualSelectedOuterAOldProject (step (texActualSelectedOuterAOldTable T) x)=
      step T (texActualSelectedOuterAOldProject x) := by
  let row:=T x.state (stationarySlotOld (by decide : 0<2) (x.tapeA x.headA)) (x.tapeB x.headB)
  change (⟨row.state,
    (fun z=>stationarySlotOld (by decide : 0<2)
      (overwrite x.tapeA x.headA (stationarySlotWord (stationarySlotPayload (by decide : 0<2) (x.tapeA x.headA)) row.writeA) z)),
      overwrite x.tapeB x.headB row.writeB,x.headA+row.moveA.delta,x.headB+row.moveB.delta⟩ : Configuration q a b)=
    ⟨row.state,overwrite (fun z=>stationarySlotOld (by decide : 0<2) (x.tapeA z)) x.headA row.writeA,
      overwrite x.tapeB x.headB row.writeB,x.headA+row.moveA.delta,x.headB+row.moveB.delta⟩
  rw [texActualSelectedOuterAWrite]

theorem texActualSelectedOuterAOldRun {q a b : Nat} (T : Table q a b) (x : Configuration q (2*a) b) :
    ∀ t,let R:=run (texActualSelectedOuterAOldTable T) x
      texActualSelectedOuterAOldProject (R t)=run T (texActualSelectedOuterAOldProject x) t ∧
      ∀ z,stationarySlotPayload (by decide : 0<2) ((R t).tapeA z)=
        stationarySlotPayload (by decide : 0<2) (x.tapeA z) := by
  intro t
  induction t with
  | zero => exact ⟨rfl,fun _=>rfl⟩
  | succ t ih =>
    let u:=run (texActualSelectedOuterAOldTable T) x t
    let row:=T u.state (stationarySlotOld (by decide : 0<2) (u.tapeA u.headA)) (u.tapeB u.headB)
    constructor
    · change texActualSelectedOuterAOldProject (step (texActualSelectedOuterAOldTable T) u)=
        step T (run T (texActualSelectedOuterAOldProject x) t)
      exact (texActualSelectedOuterAOldStep T u).trans (congrArg (step T) ih.1)
    · intro z
      change stationarySlotPayload (by decide : 0<2) (overwrite u.tapeA u.headA
        (stationarySlotWord (stationarySlotPayload (by decide : 0<2) (u.tapeA u.headA)) row.writeA) z)=_
      by_cases eq : z=u.headA
      · subst z
        simp only [overwrite]
        exact (stationarySlotPayload_word (by decide : 0<2) _ _).trans (ih.2 u.headA)
      · simp only [overwrite,ite_eq_right eq]
        exact ih.2 z

/-- Literal selected outer startup lift: the same actual raw table,
the existing A endpoint and the existing complete B record-left/lane
guide payload. No extra paid tick and no cardinal cast. -/
def texActualSelectedOuterStartupTable {q a b g : Nat} (hg : 0<g)
    (T : Table q a b) : Table q (2*a) (TexEpochRecordGuideSize g*b) :=
  texActualSelectedOuterAOldTable (texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) T)

def texActualSelectedOuterStartupProject {q a b g : Nat} (hg : 0<g)
    (x : Configuration q (2*a) (TexEpochRecordGuideSize g*b)) : Configuration q a b :=
  texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) (texActualSelectedOuterAOldProject x)

/-- Actual exact same raw run with both outer payloads retained at every
physical address and every paid prefix. Hence all raw heads, state,
header/counter/ruler projections are transported through the literal
selected old-plane read, and the B record/guide is not rewritten. -/
theorem texActualSelectedOuterStartupRun {q a b g : Nat} (hg : 0<g)
    (T : Table q a b) (x : Configuration q (2*a) (TexEpochRecordGuideSize g*b)) :
    ∀ t,let R:=run (texActualSelectedOuterStartupTable hg T) x
      texActualSelectedOuterStartupProject hg (R t)=run T (texActualSelectedOuterStartupProject hg x) t ∧
      (∀ z,stationarySlotPayload (by decide : 0<2) ((R t).tapeA z)=stationarySlotPayload (by decide : 0<2) (x.tapeA z)) ∧
      (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB z)=
        stationarySlotPayload (texEpochRecordGuidePos hg) (x.tapeB z)) := by
  intro t R
  have aEq := texActualSelectedOuterAOldRun (texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) T) x t
  have bEq := texOriginalFixedGuidePlaneOldRun (texEpochRecordGuidePos hg) T (texActualSelectedOuterAOldProject x) t
  have both : texActualSelectedOuterStartupProject hg (R t)=run T (texActualSelectedOuterStartupProject hg x) t :=
    (congrArg (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg)) aEq.1).trans bEq.1
  refine ⟨both,aEq.2,?_⟩
  intro z
  exact (congrArg (fun c=>stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) aEq.1).trans (bEq.2 z)

end TwoTapes.Physical.Preparation
