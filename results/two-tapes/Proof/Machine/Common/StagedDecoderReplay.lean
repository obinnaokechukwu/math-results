module

public import Init

@[expose] public section

/-! Conditional transition replay in the staged lower-bound decoder. -/

namespace TwoTapes.StagedDecoder

abbrev Cell (p : Nat) := Fin p × Int
abbrev TapeView (p : Nat) (Sym : Type) := Cell p → Option Sym
abbrev CommandSchedule (Cmd : Type) := Nat → Option Cmd
abbrev CoinTable := Nat → Nat → Bool

inductive Motion where
  | left | stay | right

def Motion.offset : Motion → Int
  | .left => -1
  | .stay => 0
  | .right => 1

structure Header (p : Nat) (Q : Type) where
  control : Q
  heads : Fin p → Int
  ordinal : Nat
  nextCoin : Nat

structure ReplayState (p : Nat) (Q Sym : Type) where
  header : Header p Q
  tape : TapeView p Sym

structure Action (p : Nat) (Q Sym Reply : Type) where
  control : Q
  write : Fin p → Sym
  move : Fin p → Motion
  reply : Option Reply

structure Machine (p : Nat) (Q Cmd Sym Reply : Type) where
  requestsCoin : Q → Cmd → (Fin p → Sym) → Bool
  transition : Q → Cmd → (Fin p → Sym) → Option Bool → Action p Q Sym Reply

def scannedSymbols {p : Nat} {Q Sym : Type} (s : ReplayState p Q Sym) :
    Option (Fin p → Sym) :=
  if h : ∀ i, (s.tape (i, s.header.heads i)).isSome then
    some (fun i => (s.tape (i, s.header.heads i)).get (h i))
  else none

def advance {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (coins : CoinTable)
    (s : ReplayState p Q Sym) (cmd : Cmd) (xs : Fin p → Sym) :
    ReplayState p Q Sym × Option Reply :=
  let h := s.header
  let req := M.requestsCoin h.control cmd xs
  let use := if req then some (coins h.ordinal h.nextCoin) else none
  let a := M.transition h.control cmd xs use
  (⟨{ control := a.control
      heads := fun i => h.heads i + (a.move i).offset
      ordinal := if a.reply.isSome then h.ordinal + 1 else h.ordinal
      nextCoin := if a.reply.isSome then 0 else if req then h.nextCoin + 1 else h.nextCoin },
    fun c => if c.2 = h.heads c.1 then some (a.write c.1) else s.tape c⟩, a.reply)

def decodeStep {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (cmds : CommandSchedule Cmd)
    (coins : CoinTable) (s : ReplayState p Q Sym) :
    Option (ReplayState p Q Sym × Option Reply) := do
  let cmd ← cmds s.header.ordinal
  let xs ← scannedSymbols s
  return advance M coins s cmd xs

def decode {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (cmds : CommandSchedule Cmd) (coins : CoinTable) :
    Nat → ReplayState p Q Sym → Option (ReplayState p Q Sym × List (Option Reply))
  | 0, s => some (s, [])
  | n + 1, s => do
    let (s', out) ← decodeStep M cmds coins s
    let (sf, later) ← decode M cmds coins n s'
    return (sf, out :: later)

structure Agrees {p : Nat} {Q Sym : Type} (foot : Cell p → Prop)
    (d s : ReplayState p Q Sym) : Prop where
  header : d.header = s.header
  tape : ∀ c, foot c → d.tape c = s.tape c

inductive ActualRun {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (cmds : CommandSchedule Cmd) (coins : CoinTable)
    (foot : Cell p → Prop) :
    Nat → ReplayState p Q Sym → List (Option Reply) → ReplayState p Q Sym → Prop where
  | done (s) : ActualRun M cmds coins foot 0 s [] s
  | tick {n : Nat} {s sf : ReplayState p Q Sym} {later : List (Option Reply)}
      (cmd : Cmd) (xs : Fin p → Sym)
      (hcmd : cmds s.header.ordinal = some cmd)
      (hread : ∀ i, s.tape (i, s.header.heads i) = some (xs i))
      (hfoot : ∀ i, foot (i, s.header.heads i))
      (rest : ActualRun M cmds coins foot n (advance M coins s cmd xs).1 later sf) :
      ActualRun M cmds coins foot (n + 1) s ((advance M coins s cmd xs).2 :: later) sf

private theorem scannedSymbols_eq {p : Nat} {Q Sym : Type}
    (s : ReplayState p Q Sym) (xs : Fin p → Sym)
    (h : ∀ i, s.tape (i, s.header.heads i) = some (xs i)) :
    scannedSymbols s = some xs := by
  have allSome : ∀ i : Fin p, (s.tape (i, s.header.heads i)).isSome := by
    intro i
    simp [h i]
  rw [scannedSymbols, dite_eq_left allSome]
  apply congrArg some
  funext i
  exact Option.get_of_eq_some (allSome i) (h i)

private theorem advance_agrees {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (coins : CoinTable)
    (cmd : Cmd) (xs : Fin p → Sym)
    {foot : Cell p → Prop} {d s : ReplayState p Q Sym} (h : Agrees foot d s) :
    Agrees foot (advance M coins d cmd xs).1 (advance M coins s cmd xs).1 ∧
      (advance M coins d cmd xs).2 = (advance M coins s cmd xs).2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [advance, h.header]
  · intro c hc
    by_cases he : c.2 = s.header.heads c.1
    · simp [advance, h.header, he]
    · simp [advance, h.header, he, h.tape c hc]
  · simp only [advance, h.header]

theorem decodeStep_rejects_missing_cell {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (cmds : CommandSchedule Cmd)
    (coins : CoinTable) (s : ReplayState p Q Sym)
    (i : Fin p) (h : s.tape (i, s.header.heads i) = none) :
    decodeStep M cmds coins s = none := by
  have hmissing : ¬ ∀ j : Fin p, (s.tape (j, s.header.heads j)).isSome := by
    intro hall
    have hi := hall i
    simp [h] at hi
  have hscans : scannedSymbols s = none := by
    rw [scannedSymbols, dite_eq_right hmissing]
  cases hcmd : cmds s.header.ordinal <;> simp [decodeStep, hcmd, hscans]

theorem decode_replays_on_footprint {p n : Nat} {Q Cmd Sym Reply : Type}
    {M : Machine p Q Cmd Sym Reply} {cmds : CommandSchedule Cmd} {coins : CoinTable}
    {foot : Cell p → Prop} {s sf : ReplayState p Q Sym} {replies : List (Option Reply)}
    (run : ActualRun M cmds coins foot n s replies sf) (d : ReplayState p Q Sym)
    (h : Agrees foot d s) :
    ∃ df, decode M cmds coins n d = some (df, replies) ∧ Agrees foot df sf := by
  revert d
  induction run with
  | done s =>
    intro d h
    exact ⟨d, rfl, h⟩
  | @tick n s sf later cmd xs hcmd hread hfoot rest ih =>
    intro d hd
    have hreadD (i : Fin p) : d.tape (i, d.header.heads i) = some (xs i) := by
      rw [hd.header, hd.tape _ (hfoot i), hread i]
    have hstep : decodeStep M cmds coins d = some (advance M coins d cmd xs) := by
      simp [decodeStep, hd.header, hcmd, scannedSymbols_eq d xs hreadD]
    have hadv := advance_agrees M coins cmd xs hd
    obtain ⟨df, hnext, hfinal⟩ := ih (advance M coins d cmd xs).1 hadv.1
    refine ⟨df, ?_, hfinal⟩
    simp [decode, hstep, hnext, hadv.2]

theorem unscanned_preserves_cell {p n : Nat} {Q Cmd Sym Reply : Type}
    {M : Machine p Q Cmd Sym Reply} {cmds : CommandSchedule Cmd} {coins : CoinTable}
    {foot : Cell p → Prop} {s sf : ReplayState p Q Sym} {replies : List (Option Reply)}
    (run : ActualRun M cmds coins foot n s replies sf) {c : Cell p} (h : ¬ foot c) :
    sf.tape c = s.tape c := by
  induction run with
  | done s => rfl
  | @tick n s sf later cmd xs hcmd hread hfoot rest ih =>
    have hne : c.2 ≠ s.header.heads c.1 := by
      intro hpos
      apply h
      cases c with
      | mk i z =>
        change z = s.header.heads i at hpos
        rw [hpos]
        exact hfoot i
    calc
      _ = (advance M coins s cmd xs).1.tape c := ih
      _ = _ := by simp [advance, hne]

end TwoTapes.StagedDecoder
