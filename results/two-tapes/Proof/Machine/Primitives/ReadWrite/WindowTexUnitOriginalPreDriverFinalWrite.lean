module
public import WindowTexUnitOriginalPreDriverReportAccept

@[expose] public section
namespace TwoTapes.Physical.Preparation

open TwoTapes.TrailingInput

/-- The finite return family keeps the next virtual control and uses
all five actual retained records. It does not treat a bare common
mode number as an encoding of the virtual state. -/
def texUnitOriginalCloseControl {q v b k g : Nat} (E : TexUnitRecordState b ≃ Fin q)
    (virtualNext : Fin v → OriginalPaperParallelAction k (Fin g) →
      (Fin 5 → Fin b) → Fin v)
    (returnMode : Fin v → Fin q)
    (oldMode : Fin q) (ctrl : Fin v) (cmd : OriginalPaperParallelAction k (Fin g))
    (next : TexUnitOriginalPortState q v k g) : TexUnitOriginalPortState q v k g :=
  match E.symm oldMode,next with
  | .inl (stage,mem),.writing nextMode _ _ =>
    if stage.val=9 ∧ nextMode=texUnitReturned E then
      let v' := virtualNext ctrl cmd mem
      .old (returnMode v') v'
    else next
  | _,_ => next

/-- Same original pre-driver program with exactly the final writing
control redirected into the finite return family. All other rows are
the original program or its existing literal bank rows. -/
def texUnitOriginalPreProgramReturn {q a b v k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q) (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState q v k g)
      (Fin a ⊕ Fin b) (Fin g))
    (virtualNext : Fin v → OriginalPaperParallelAction k (Fin g) →
      (Fin 5 → Fin b) → Fin v)
    (returnMode : Fin v → Fin q) :
    OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState q v k g)
      (Fin a ⊕ Fin b) (Fin g) :=
  let base := texUnitOriginalPreProgram E symbol putRecord old
  { base with
    workTick := fun st xs bit =>
      let r := base.workTick st xs bit
      match st with
      | .writing p v cmd =>
        { r with control := texUnitOriginalCloseControl E virtualNext returnMode p v cmd r.control }
      | _ => r }

theorem texUnitOriginalPreProgramReturnOld {q a b v k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q) (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState q v k g)
      (Fin a ⊕ Fin b) (Fin g))
    (virtualNext : Fin v → OriginalPaperParallelAction k (Fin g) →
      (Fin 5 → Fin b) → Fin v)
    (returnMode : Fin v → Fin q)
    (p : Fin q) (ctrl : Fin v) (xs : Fin 2 → Fin a ⊕ Fin b) (bit : Option Bool)
    (cmd : OriginalPaperParallelAction k (Fin g)) :
    let P := texUnitOriginalPreProgramReturn E symbol putRecord old virtualNext returnMode
    P.asks (.old p ctrl) xs=old.asks (.old p ctrl) xs ∧
    P.workTick (.old p ctrl) xs bit=old.workTick (.old p ctrl) xs bit ∧
    P.accept (.old p ctrl) cmd=old.accept (.old p ctrl) cmd := by
  exact ⟨rfl,rfl,rfl⟩

/-- Exact paid final write of the actual command-latched bank in the
original pre-driver. No second report or cursor advance is emitted;
the physical row still updates column zero and stays at the two homes. -/
theorem texUnitOriginalPreDriverFinalWrite {q a b v k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q) (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState q v k g)
      (Fin a ⊕ Fin b) (Fin g))
    (virtualNext : Fin v → OriginalPaperParallelAction k (Fin g) →
      (Fin 5 → Fin b) → Fin v)
    (returnMode : Fin v → Fin q)
    (ctrl : Fin v) (mem : Fin 5 → Fin b)
    (cmd : OriginalPaperParallelAction k (Fin g))
    (x : Fin a) (y : Fin b)
    (latched : Option (OriginalPaperParallelAction k (Fin g))) :
    let P := texUnitOriginalPreProgramReturn E symbol putRecord old virtualNext returnMode
    let D := originalPaperPreDriver P
    let xs : Fin 2 → Fin a ⊕ Fin b := fun i => if i=0 then .inl x else .inr y
    let received := fun j => ((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
    let edit := texUnitSingleRoundRecord symbol putRecord (fun _ => received) (mem 2) y 0
    let v' := virtualNext ctrl cmd mem
    D.transition (.working (.writing (texUnitWriteMode E 4 mem) ctrl cmd))
      latched none xs none=
      ⟨⟨.working (.old (returnMode v') v'),
          (fun i => if i=0 then .inl x else .inr edit),fun _ => .stay,none⟩,false⟩ := by
  intro P D xs received edit v'
  have row := texUnitFiveRecordLastRow E symbol putRecord (fun _ => received) mem x y
  change originalPaperPreWorkLift (P.workTick (.writing (texUnitWriteMode E 4 mem) ctrl cmd) xs none)=_
  unfold P texUnitOriginalPreProgramReturn texUnitOriginalPreProgram
  dsimp only
  have x0 : xs 0=Sum.inl x := rfl
  have x1 : xs 1=Sum.inr y := rfl
  rw [x0,x1]
  change originalPaperPreWorkLift
    (let r := texUnitFiveRecordTable E symbol putRecord (fun _ => received) (texUnitWriteMode E 4 mem) x y
     let c := TexUnitOriginalPortState.writing r.state ctrl cmd
     ⟨texUnitOriginalCloseControl E virtualNext returnMode (texUnitWriteMode E 4 mem) ctrl cmd c,
       (fun i => if i=0 then Sum.inl r.writeA else Sum.inr r.writeB),
       (fun i => if i=0 then texUnitMotionToOriginal r.moveA else texUnitMotionToOriginal r.moveB),none⟩)=_
  rw [row]
  have finalCtrl : texUnitOriginalCloseControl E virtualNext returnMode (texUnitWriteMode E 4 mem)
      ctrl cmd (.writing (texUnitReturned E) ctrl cmd)=.old (returnMode v') v' := by
    unfold texUnitOriginalCloseControl texUnitWriteMode
    rw [E.symm_apply_apply]
    change (if (9 : Nat)=9 ∧ texUnitReturned E=texUnitReturned E then
      TexUnitOriginalPortState.old (returnMode v') v'
      else TexUnitOriginalPortState.writing (texUnitReturned E) ctrl cmd)=_
    exact ite_eq_left (show (9 : Nat)=9 ∧ texUnitReturned E=texUnitReturned E from ⟨rfl,rfl⟩)
  change originalPaperPreWorkLift
    ⟨texUnitOriginalCloseControl E virtualNext returnMode (texUnitWriteMode E 4 mem)
        ctrl cmd (TexUnitOriginalPortState.writing (texUnitReturned E) ctrl cmd),
      (fun i : Fin 2 => if i=0 then (Sum.inl x : Fin a ⊕ Fin b) else Sum.inr edit),
      (fun i : Fin 2 => if i=0 then texUnitMotionToOriginal .stay
        else texUnitMotionToOriginal .stay),
      (none : Option (Fin k → Fin g))⟩=_
  simp only [finalCtrl, texUnitMotionToOriginal, ite_self, originalPaperPreWorkLift]

end TwoTapes.Physical.Preparation
