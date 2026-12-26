module
public import WindowTexUnitMountedOriginalReaderRows

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- The bank's finite index u is independent of the genuine old
controller size q. All controls and both tape alphabets are fixed once. -/
abbrev TexUnitSplitControl (q u v k g : Nat) :=
  (Fin q × Fin v) ⊕ TexUnitMountedControl u v k g

/-- The old-marker tag of the bank is only its finite local terminal
marker. Its numeric index is never reinterpreted as an old Fin q index.
The genuine old caller opcode-return mode is fixed at installation. -/
def texUnitSplitReembed {q u v k g : Nat} (ret : Fin q)
    (st : TexUnitMountedControl u v k g) : TexUnitSplitControl q u v k g :=
  match st with
  | .inr (.old _ virtual) => .inl (ret,virtual)
  | _ => .inr st

def texUnitSplitOriginalProgram {q u a b v k g : Nat}
    (old : Table q a b) (zero ret : Fin q) (launch : Fin u) (high : Fin a → Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g)) :
    OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g) where
  asks := fun st xs => match st with
    | .inl _ => false
    | .inr u => unit.asks u xs
  accept := fun st cmd => match st with
    | .inl _ => st
    | .inr u => texUnitSplitReembed ret (unit.accept u cmd)
  workTick := fun st xs coin => match st with
    | .inr u =>
      let r := unit.workTick u xs coin
      ⟨texUnitSplitReembed ret r.control,r.write,r.move,r.reply⟩
    | .inl (p,v) =>
      match xs 0,xs 1 with
      | .inl a,.inr b =>
        if p=zero ∧ high a=true then
          ⟨.inr (.inl (launch,v)),xs,fun _ => .stay,none⟩
        else texTwoTapeOriginalRow (old p a b) (fun next => .inl (next,v)) none
      | _,_ => ⟨st,xs,fun _ => .stay,none⟩

/-- Every nonintercepted original physical row has the exact old
successor, writes and moves, and introduces no original port event. -/
theorem texUnitSplitOriginalOldRow {q u a b v k g : Nat}
    (old : Table q a b) (zero ret p : Fin q) (launch : Fin u) (high : Fin a → Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (ctrl : Fin v) (c : Configuration q a b) (state : c.state=p) (away : p≠zero) :
    let P := texUnitSplitOriginalProgram old zero ret launch high unit
    let xs := texTwoTapeOriginalScan c
    let st : TexUnitSplitControl q u v k g := .inl (p,ctrl)
    P.asks st xs=false ∧
    P.workTick st xs none=
      texTwoTapeOriginalRow (old c.state (c.tapeA c.headA) (c.tapeB c.headB))
        (fun next => .inl (next,ctrl)) none := by
  intro P xs st
  have onA : xs 0=Sum.inl (c.tapeA c.headA) := rfl
  have onB : xs 1=Sum.inr (c.tapeB c.headB) := rfl
  have notLaunch : ¬ (p=zero ∧ high (c.tapeA c.headA)=true) := fun h => away h.1
  refine ⟨rfl,?_⟩
  unfold P st texUnitSplitOriginalProgram
  dsimp only
  rw [onA,onB]
  dsimp only
  rw [ite_eq_right notLaunch,state]

/-- The one actual zero row enters the bank's *independent* read code,
without changing the old scanned words, movement or reported value. -/
theorem texUnitSplitOriginalZeroRow {q u a b v k g : Nat}
    (old : Table q a b) (zero ret : Fin q) (launch : Fin u) (high : Fin a → Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (ctrl : Fin v) (c : Configuration q a b)
    (unitHigh : high (c.tapeA c.headA)=true) :
    let P := texUnitSplitOriginalProgram old zero ret launch high unit
    let xs := texTwoTapeOriginalScan c
    P.workTick (.inl (zero,ctrl)) xs none=
      ⟨.inr (.inl (launch,ctrl)),xs,fun _ => .stay,none⟩ := by
  intro P xs
  have onA : xs 0=Sum.inl (c.tapeA c.headA) := rfl
  have onB : xs 1=Sum.inr (c.tapeB c.headB) := rfl
  unfold P texUnitSplitOriginalProgram
  dsimp only
  rw [onA,onB]
  dsimp only
  rw [ite_eq_left (show zero=zero ∧ high (c.tapeA c.headA)=true from ⟨rfl,unitHigh⟩)]

/-- Bank instructions do not acquire any additional effect during
installation. Only the terminal marker's successor enters old space. -/
theorem texUnitSplitOriginalBankRow {q u a b v k g : Nat}
    (old : Table q a b) (zero ret : Fin q) (launch : Fin u) (high : Fin a → Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (st : TexUnitMountedControl u v k g) (xs : Fin 2 → TexTwoTapeOriginalWord a b)
    (coin : Option Bool) (cmd : OriginalPaperParallelAction k (Fin g)) :
    let P := texUnitSplitOriginalProgram old zero ret launch high unit
    let r := unit.workTick st xs coin
    P.asks (.inr st) xs=unit.asks st xs ∧
    P.accept (.inr st) cmd=texUnitSplitReembed ret (unit.accept st cmd) ∧
    P.workTick (.inr st) xs coin=⟨texUnitSplitReembed ret r.control,r.write,r.move,r.reply⟩ := by
  exact ⟨rfl,rfl,rfl⟩

theorem texUnitSplitOriginalTerminalReembed {q u v k g : Nat}
    (returned : Fin q) (mark : Fin u) (ctrl : Fin v) :
    texUnitSplitReembed returned (.inr (.old mark ctrl) : TexUnitMountedControl u v k g)=
      .inl (returned,ctrl) := rfl

end TwoTapes.Physical.Preparation
