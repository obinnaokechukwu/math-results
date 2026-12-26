module
public import WindowTexUnitControlledReportAcceptWrite
public import TrailingOriginalPaperPhysicalPrePort

@[expose] public section
namespace TwoTapes.Physical.Preparation

open TwoTapes.TrailingInput

/-- Original driver work control. The transition to `writing` carries
the entire action the real original input driver accepted. The physical
bank mode continues to carry all five observed record words. -/
inductive TexUnitOriginalPortState (q v k g : Nat) where
  | old (physical : Fin q) (virtual : Fin v)
  | reportDue (physical : Fin q) (virtual : Fin v)
  | commandDue (physical : Fin q) (virtual : Fin v)
  | writing (physical : Fin q) (virtual : Fin v)
      (cmd : OriginalPaperParallelAction k (Fin g))

def texUnitMotionFromOriginal : TwoTapes.StagedDecoder.Motion → Motion
  | .left => .left | .stay => .stay | .right => .right

def texUnitMotionToOriginal : Motion → TwoTapes.StagedDecoder.Motion
  | .left => .left | .stay => .stay | .right => .right

/-- Refine the local labels into the repository's genuine original
pre-move driver. Both report emission and input consultation are
stationary echo work instructions in this serial realization; they
are not silently discarded from the original driver's paid work. -/
def texUnitOriginalPreProgram {q a b v k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q) (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState q v k g)
      (Fin a ⊕ Fin b) (Fin g)) :
    OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState q v k g)
      (Fin a ⊕ Fin b) (Fin g) where
  asks := fun st xs => match st with
    | .old p v => old.asks (.old p v) xs
    | _ => false
  workTick := fun st xs bit => match st with
    | .old p v => old.workTick (.old p v) xs bit
    | .reportDue p v =>
      match texUnitPortReadyMemory E p with
      | none => ⟨st,xs,fun _ => .stay,none⟩
      | some mem => ⟨.commandDue p v,xs,fun _ => .stay,some (texUnitEnteredReport symbol mem)⟩
    | .commandDue _ _ => ⟨st,xs,fun _ => .stay,none⟩
    | .writing p v cmd =>
      match xs 0,xs 1 with
      | .inl x,.inr y =>
        let received := fun j => ((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
        let r := texUnitFiveRecordTable E symbol putRecord (fun _ => received) p x y
        ⟨.writing r.state v cmd,
          (fun i => if i=0 then .inl r.writeA else .inr r.writeB),
          (fun i => if i=0 then texUnitMotionToOriginal r.moveA
            else texUnitMotionToOriginal r.moveB),none⟩
      | _,_ => ⟨st,xs,fun _ => .stay,none⟩
  accept := fun st cmd => match st with
    | .commandDue p v => .writing p v cmd
    | .old p v => old.accept (.old p v) cmd
    | _ => st

/-- Pointwise exactly the original external driver instruction: emit
the old center before consultation; subsequently accept only the actual
fresh action and advance the input cursor in one stationary echo tick. -/
theorem texUnitOriginalDriverReportAccept {q a b v k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q) (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState q v k g)
      (Fin a ⊕ Fin b) (Fin g))
    (mode : Fin q) (ctrl : Fin v) (mem : Fin 5 → Fin b)
    (ready : texUnitPortReadyMemory E mode=some mem)
    (xs : Fin 2 → Fin a ⊕ Fin b)
    (latched : Option (OriginalPaperParallelAction k (Fin g)))
    (fresh : OriginalPaperParallelAction k (Fin g)) :
    let P := texUnitOriginalPreProgram E symbol putRecord old
    let D := originalPaperPreDriver P
    D.transition (.working (.reportDue mode ctrl)) latched none xs none=
      ⟨⟨.inputReady (.commandDue mode ctrl),xs,fun _ => .stay,
        some (texUnitEnteredReport symbol mem)⟩,false⟩ ∧
    D.transition (.inputReady (.commandDue mode ctrl)) latched (some fresh) xs none=
      ⟨⟨.working (.writing mode ctrl fresh),xs,fun _ => .stay,none⟩,true⟩ := by
  intro P D
  constructor
  · change originalPaperPreWorkLift (P.workTick (.reportDue mode ctrl) xs none)=_
    let emitted : TwoTapes.StagedDecoder.Action 2 (TexUnitOriginalPortState q v k g)
        (Fin a ⊕ Fin b) (Fin k → Fin g) :=
      ⟨TexUnitOriginalPortState.commandDue mode ctrl,xs,fun _ => .stay,
        some (texUnitEnteredReport symbol mem)⟩
    have row : P.workTick (TexUnitOriginalPortState.reportDue mode ctrl) xs none=emitted := by
      change ((match texUnitPortReadyMemory E mode with
        | none => ⟨TexUnitOriginalPortState.reportDue mode ctrl,xs,fun _ => .stay,none⟩
        | some found => ⟨TexUnitOriginalPortState.commandDue mode ctrl,xs,fun _ => .stay,
            some (texUnitEnteredReport symbol found)⟩) :
        TwoTapes.StagedDecoder.Action 2 (TexUnitOriginalPortState q v k g)
          (Fin a ⊕ Fin b) (Fin k → Fin g))=emitted
      simp only [ready,emitted]
    calc
      _ = originalPaperPreWorkLift emitted := congrArg originalPaperPreWorkLift row
      _ = _ := rfl
  · rfl

theorem texUnitOriginalPreProgramOldRows {q a b v k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q) (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState q v k g)
      (Fin a ⊕ Fin b) (Fin g))
    (p : Fin q) (v : Fin v) (xs : Fin 2 → Fin a ⊕ Fin b) (bit : Option Bool)
    (cmd : OriginalPaperParallelAction k (Fin g)) :
    let P := texUnitOriginalPreProgram E symbol putRecord old
    P.asks (.old p v) xs=old.asks (.old p v) xs ∧
    P.workTick (.old p v) xs bit=old.workTick (.old p v) xs bit ∧
    P.accept (.old p v) cmd=old.accept (.old p v) cmd := by
  exact ⟨rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
