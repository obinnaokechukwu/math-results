module
public import WindowTexTwoTapeOriginalPhysicalWorkAdapter
public import WindowTexUnitOriginalPreDriverFinalWrite

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Reader modes are a disjoint fixed control family, not an earlier
positive branch or a fabricated read-done configuration. -/
abbrev TexUnitMountedControl (q v k g : Nat) :=
  (Fin q × Fin v) ⊕ TexUnitOriginalPortState q v k g

def texUnitMountedReadNext {q v k g : Nat} (last : Bool) (ctrl : Fin v)
    (mode : Fin q) : TexUnitMountedControl q v k g :=
  if last then .inr (.reportDue mode ctrl) else .inl (mode,ctrl)

/-- Complete local interactive program: reader uses the exact five
physical rows; fifth paid row enters the genuine report-due control.
Port, accepted writes and returned-family mapping use the genuine
pre-driver bridge. No phase allocation takes place during a call. -/
def texUnitMountedPreProgram {q a b v k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q) (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (dummy : TexUnitExternalCommand k g)
    (base : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState q v k g)
      (TexTwoTapeOriginalWord a b) (Fin g)) :
    OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl q v k g)
      (TexTwoTapeOriginalWord a b) (Fin g) where
  asks := fun st xs => match st with
    | .inl _ => false
    | .inr old => base.asks old xs
  accept := fun st action => match st with
    | .inl _ => st
    | .inr old => .inr (base.accept old action)
  workTick := fun st xs coin => match st with
    | .inr old =>
      let r := base.workTick old xs coin
      ⟨.inr r.control,r.write,r.move,r.reply⟩
    | .inl (mode,ctrl) =>
      match E.symm mode,xs 0,xs 1 with
      | .inl (phase,_),.inl x,.inr y =>
        if phase.val<5 then
          texTwoTapeOriginalRow
            (texUnitFiveRecordTable E symbol putRecord (fun _ => dummy) mode x y)
            (texUnitMountedReadNext (decide (phase.val=4)) ctrl) none
        else ⟨st,xs,fun _ => .stay,none⟩
      | _,_,_ => ⟨st,xs,fun _ => .stay,none⟩

/-- Every read work row is literally the verified physical bank row.
The last reader state routes to report-due but issues no pre-report
until the separate next original-driver work instruction. -/
theorem texUnitMountedPreProgramReadRow {q a b v k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q) (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (dummy : TexUnitExternalCommand k g)
    (base : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState q v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (c : Configuration q a b) (ctrl : Fin v) (i : Fin 5) (mem : Fin 5 → Fin b)
    (state : c.state=texUnitReadMode E i mem) :
    let P := texUnitMountedPreProgram E symbol putRecord dummy base
    let T := texUnitFiveRecordTable (a:=a) E symbol putRecord (fun _ => dummy)
    let xs := texTwoTapeOriginalScan c
    let ch := (Sum.inl (c.state,ctrl) : TexUnitMountedControl q v k g)
    P.asks ch xs=false ∧
    P.workTick ch xs none=
      texTwoTapeOriginalRow (T c.state (c.tapeA c.headA) (c.tapeB c.headB))
        (texUnitMountedReadNext (decide (i.val=4)) ctrl) none := by
  intro P T xs ch
  refine ⟨rfl,?_⟩
  have at0 : xs 0=Sum.inl (c.tapeA c.headA) := rfl
  have at1 : xs 1=Sum.inr (c.tapeB c.headB) := rfl
  unfold P ch texUnitMountedPreProgram
  dsimp only
  rw [at0,at1,state]
  unfold texUnitReadMode
  rw [E.symm_apply_apply]
  dsimp only
  rw [ite_eq_left i.isLt]

theorem texUnitMountedPreProgramOldRows {q a b v k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q) (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (dummy : TexUnitExternalCommand k g)
    (base : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState q v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (old : TexUnitOriginalPortState q v k g) (xs : Fin 2 → TexTwoTapeOriginalWord a b)
    (coin : Option Bool) (input : OriginalPaperParallelAction k (Fin g)) :
    let P := texUnitMountedPreProgram E symbol putRecord dummy base
    let r := base.workTick old xs coin
    P.asks (.inr old) xs=base.asks old xs ∧
    P.accept (.inr old) input=.inr (base.accept old input) ∧
    P.workTick (.inr old) xs coin=⟨.inr r.control,r.write,r.move,r.reply⟩ := by
  exact ⟨rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
