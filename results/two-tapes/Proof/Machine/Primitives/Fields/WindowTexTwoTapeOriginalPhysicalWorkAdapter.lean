module
public import TwoTapes.Physical
public import TrailingOriginalPaperPhysicalPrePort

@[expose] public section
namespace TwoTapes.Physical.Preparation

open TwoTapes.TrailingInput

abbrev TexTwoTapeOriginalWord (a b : Nat) := Fin a ⊕ Fin b

def texTwoTapeOriginalHeads {q a b : Nat} (c : Configuration q a b) : Fin 2 → Int :=
  fun i => if i=0 then c.headA else c.headB

def texTwoTapeOriginalTape {q a b : Nat} (c : Configuration q a b) :
    TwoTapes.StagedDecoder.TapeView 2 (TexTwoTapeOriginalWord a b) :=
  fun z => some (if z.1=0 then Sum.inl (c.tapeA z.2) else Sum.inr (c.tapeB z.2))

def texTwoTapeOriginalConfig {q a b : Nat} {Q : Type}
    (c : Configuration q a b) (control : Q) (ordinal coin : Nat) :
    TwoTapes.StagedDecoder.ReplayState 2 Q (TexTwoTapeOriginalWord a b) :=
  ⟨⟨control,texTwoTapeOriginalHeads c,ordinal,coin⟩,texTwoTapeOriginalTape c⟩

def texTwoTapeOriginalScan {q a b : Nat} (c : Configuration q a b) :
    Fin 2 → TexTwoTapeOriginalWord a b :=
  fun i => if i=0 then Sum.inl (c.tapeA c.headA) else Sum.inr (c.tapeB c.headB)

def texTwoTapeOriginalMotion : Motion → TwoTapes.StagedDecoder.Motion
  | .left => .left | .stay => .stay | .right => .right

theorem texTwoTapeOriginalMotionOffset (m : Motion) :
    (texTwoTapeOriginalMotion m).offset=m.delta := by cases m <;> rfl

/-- Literal row encoding, with both physical tapes represented as tagged
components of the one fixed alphabet. No work tape or new independent
field is allocated. The control map permits the read→report transition
without changing any physical row data. -/
def texTwoTapeOriginalRow {q a b : Nat} {Q Reply : Type} (r : Instruction q a b)
    (next : Fin q → Q) (reply : Option Reply) :
    TwoTapes.StagedDecoder.Action 2 Q (TexTwoTapeOriginalWord a b) Reply :=
  ⟨next r.state,
    fun i => if i=0 then Sum.inl r.writeA else Sum.inr r.writeB,
    fun i => texTwoTapeOriginalMotion (if i=0 then r.moveA else r.moveB),
    reply⟩

theorem texTwoTapeOriginalScannedCells {q a b : Nat} {Q : Type}
    (c : Configuration q a b) (ctrl : Q) (ordinal coin : Nat) :
    ∀ i, (texTwoTapeOriginalConfig c ctrl ordinal coin).tape
      (i,(texTwoTapeOriginalConfig c ctrl ordinal coin).header.heads i)=
      some (texTwoTapeOriginalScan c i) := by
  intro i
  by_cases h : i=0 <;> simp [texTwoTapeOriginalConfig,texTwoTapeOriginalTape,
    texTwoTapeOriginalHeads,texTwoTapeOriginalScan,h]

/-- A genuine physical bank row, embedded in the repository's original
`advance` work semantics. The work step reads the exact actual marks,
preserves all other locations, and changes both physical heads exactly
as `Physical.step` does. Ordinal/coin updates are exposed explicitly. -/
theorem texTwoTapeOriginalAdvanceRow {q a b : Nat} {Q Reply : Type}
    (T : Table q a b) (c : Configuration q a b)
    (ctrl : Q) (next : Fin q → Q) (reply : Option Reply)
    (coins : TwoTapes.StagedDecoder.CoinTable) (ordinal coin : Nat) :
    let r := T c.state (c.tapeA c.headA) (c.tapeB c.headB)
    let F : TwoTapes.StagedDecoder.Machine 2 Q Unit (TexTwoTapeOriginalWord a b) Reply :=
      ⟨fun _ _ _ => false,fun _ _ _ _ => texTwoTapeOriginalRow r next reply⟩
    let y := step T c
    TwoTapes.StagedDecoder.advance F coins (texTwoTapeOriginalConfig c ctrl ordinal coin)
      () (texTwoTapeOriginalScan c)=
    (texTwoTapeOriginalConfig y (next y.state)
      (if reply.isSome then ordinal+1 else ordinal)
      (if reply.isSome then 0 else coin),reply) := by
  intro r F y
  have heads : (fun i => texTwoTapeOriginalHeads c i+
      ((texTwoTapeOriginalRow r next reply).move i).offset)=texTwoTapeOriginalHeads y := by
    funext i
    by_cases h : i=0 <;> simp [texTwoTapeOriginalHeads,texTwoTapeOriginalRow,
      texTwoTapeOriginalMotionOffset,h,y,step,r]
  have tapes : (fun z : TwoTapes.StagedDecoder.Cell 2 =>
      if z.2=texTwoTapeOriginalHeads c z.1 then some ((texTwoTapeOriginalRow r next reply).write z.1)
      else texTwoTapeOriginalTape c z)=texTwoTapeOriginalTape y := by
    funext z
    rcases z with ⟨i,z⟩
    by_cases h : i=0
    · by_cases atHead : z=c.headA <;> simp [texTwoTapeOriginalHeads,texTwoTapeOriginalRow,
        texTwoTapeOriginalTape,h,y,step,r,overwrite,atHead]
    · by_cases atHead : z=c.headB <;> simp [texTwoTapeOriginalHeads,texTwoTapeOriginalRow,
        texTwoTapeOriginalTape,h,y,step,r,overwrite,atHead]
  change ((⟨⟨next r.state,
      (fun i : Fin 2 => texTwoTapeOriginalHeads c i+
        ((texTwoTapeOriginalRow r next reply).move i).offset),
      (if reply.isSome then ordinal+1 else ordinal),
      (if reply.isSome then 0 else coin)⟩,
      (fun z : TwoTapes.StagedDecoder.Cell 2 =>
        if z.2=texTwoTapeOriginalHeads c z.1 then
          some ((texTwoTapeOriginalRow r next reply).write z.1)
        else texTwoTapeOriginalTape c z)⟩ :
        TwoTapes.StagedDecoder.ReplayState 2 Q (TexTwoTapeOriginalWord a b)),reply)=_
  rw [heads,tapes]
  rfl

end TwoTapes.Physical.Preparation
