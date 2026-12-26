module

public import TrailingOriginalSelectedWholeError

@[expose] public section

/-! Section 7's actual single-post-move tape reply, on the original
parallel binary-store command word. The virtual tapes use the existing
StagedDecoder.advance, not another transition model. -/

namespace TwoTapes.StagedDecoder

def originalVirtualStoreMotion : StoreOp → Motion
  | .push _ => .right
  | .pop => .left
  | .test => .stay

def originalVirtualStoreWrite {Sym : Type} (encode : Bool → Sym) (dummy : Sym) :
    StoreOp → Sym
  | .push b => encode b
  | .pop => dummy
  | .test => dummy

/-- The Unit reply advances the existing ordinal once per virtual
action. The actual virtual report is the new state's scan, not the
Unit clock marker or the pre-move scanned tuple. -/
def originalVirtualStoreMachine {κ : Nat} {Sym : Type}
    (encode : Bool → Sym) (dummy : Sym) :
    Machine κ Unit (StoreTuple κ) Sym Unit where
  requestsCoin := fun _ _ _ => false
  transition := fun _ commands _ _ =>
    ⟨(), fun i => originalVirtualStoreWrite encode dummy (commands i),
      fun i => originalVirtualStoreMotion (commands i), some ()⟩

def originalVirtualStoreStackNext : StoreOp → List Bool → List Bool
  | .push b, stack => b :: stack
  | .pop, stack => stack.tail
  | .test, stack => stack

/-- Literal logical store reply. The theorem's actual pop and test
cases are nonempty, so the false fallbacks are never used there. -/
def originalVirtualStoreLogicalReply : StoreOp → List Bool → Bool
  | .push b, _ => b
  | .pop, stack => stack.head?.getD false
  | .test, stack => !stack.isEmpty

def originalVirtualDecodeBit {Sym : Type} [DecidableEq Sym]
    (encode : Bool → Sym) (symbol : Sym) : Bool :=
  if symbol = encode true then true else false

/-- A deterministic conversion of one whole actual post-move report.
Push echoes and nonempty tests do not read a second report. -/
def originalVirtualStoreReportReply {κ : Nat} {Sym : Type} [DecidableEq Sym]
    (encode : Bool → Sym) (commands : StoreTuple κ) (report : Fin κ → Sym) :
    Fin κ → Bool :=
  fun i => match commands i with
    | .push b => b
    | .pop => originalVirtualDecodeBit encode (report i)
    | .test => true

/-- List heads are tops: the cell below the head is true stack index
zero, and the head itself is the first free cell. -/
def OriginalVirtualStoreTapeFrame {κ : Nat} {Sym : Type}
    (encode : Bool → Sym) (s : ReplayState κ Unit Sym)
    (stacks : Fin κ → List Bool) : Prop :=
  ∀ (i : Fin κ) (j : Nat) (bit : Bool), (stacks i)[j]? = some bit →
    s.tape (i, s.header.heads i - (j : Int) - 1) = some (encode bit)

theorem original_virtual_store_advance_ignores_read_and_coins {κ : Nat} {Sym : Type}
    (encode : Bool → Sym) (dummy : Sym) (s : ReplayState κ Unit Sym)
    (commands : StoreTuple κ) (xs ys : Fin κ → Sym) (coins other : CoinTable) :
    advance (originalVirtualStoreMachine encode dummy) coins s commands xs =
      advance (originalVirtualStoreMachine encode dummy) other s commands ys := rfl

/-- Authentically blank total tape and origin heads. -/
def originalVirtualStoreBlank {κ : Nat} {Sym : Type} (blank : Sym) :
    ReplayState κ Unit Sym :=
  ⟨⟨(), fun _ => 0, 0, 0⟩, fun _ => some blank⟩

theorem original_virtual_store_blank_frame {κ : Nat} {Sym : Type}
    (encode : Bool → Sym) (blank : Sym) :
    OriginalVirtualStoreTapeFrame encode (originalVirtualStoreBlank (κ := κ) blank)
      (fun _ => []) := by
  intro _i j bit absent
  have bad : (none : Option Bool) = some bit :=
    List.getElem?_nil.symm.trans absent
  cases bad

private theorem original_virtual_full_before {κ : Nat} {Sym : Type}
    (s : ReplayState κ Unit Sym) (total : ∀ c, (s.tape c).isSome) :
    ∃ scanned, scannedSymbols s = some scanned := by
  have atHead (i : Fin κ) : (s.tape (i, s.header.heads i)).isSome := total _
  refine ⟨fun i => (s.tape (i, s.header.heads i)).get (atHead i), ?_⟩
  unfold scannedSymbols
  exact dite_eq_left atHead

private theorem original_virtual_full_after {κ : Nat} {Sym : Type}
    (encode : Bool → Sym) (dummy : Sym) (coins : CoinTable)
    (s : ReplayState κ Unit Sym) (commands : StoreTuple κ) (xs : Fin κ → Sym)
    (total : ∀ c, (s.tape c).isSome) :
    ∀ c, ((advance (originalVirtualStoreMachine encode dummy) coins s commands xs).1.tape c).isSome := by
  intro c
  have cell :
      (advance (originalVirtualStoreMachine encode dummy) coins s commands xs).1.tape c =
        if c.2 = s.header.heads c.1 then
          some (originalVirtualStoreWrite encode dummy (commands c.1)) else s.tape c := rfl
  by_cases same : c.2 = s.header.heads c.1
  · exact Eq.mpr (congrArg (fun v : Option Sym => v.isSome = true)
      (cell.trans (ite_eq_left same))) rfl
  · exact Eq.mpr (congrArg (fun v : Option Sym => v.isSome = true)
      (cell.trans (ite_eq_right same))) (total c)

private theorem original_virtual_store_post_frame {κ : Nat} {Sym : Type}
    (encode : Bool → Sym) (dummy : Sym) (coins : CoinTable)
    (s : ReplayState κ Unit Sym) (commands : StoreTuple κ) (xs : Fin κ → Sym)
    (stacks : Fin κ → List Bool) (frame : OriginalVirtualStoreTapeFrame encode s stacks) :
    let next := (advance (originalVirtualStoreMachine encode dummy) coins s commands xs).1
    OriginalVirtualStoreTapeFrame encode next
      (fun i => originalVirtualStoreStackNext (commands i) (stacks i)) := by
  intro next i j bit hit
  change (originalVirtualStoreStackNext (commands i) (stacks i))[j]? = some bit at hit
  have headLaw : next.header.heads i =
      s.header.heads i + (originalVirtualStoreMotion (commands i)).offset := rfl
  have cellLaw (z : Int) : next.tape (i,z) =
      if z = s.header.heads i then some (originalVirtualStoreWrite encode dummy (commands i))
      else s.tape (i,z) := rfl
  cases op : commands i with
  | push b =>
    have update : originalVirtualStoreStackNext (commands i) (stacks i) = b :: stacks i :=
      congrArg (fun c => originalVirtualStoreStackNext c (stacks i)) op
    rw [update] at hit
    have headAt : next.header.heads i = s.header.heads i + 1 :=
      headLaw.trans (congrArg (fun c => s.header.heads i + (originalVirtualStoreMotion c).offset) op)
    cases j with
    | zero =>
      have first : (b :: stacks i)[0]? = some b := List.getElem?_cons_zero
      have bEq : b = bit := Option.some.inj (first.symm.trans hit)
      have put : originalVirtualStoreWrite encode dummy (commands i) = encode b :=
        congrArg (originalVirtualStoreWrite encode dummy) op
      have pos : next.header.heads i - ((0 : Nat) : Int) - 1 = s.header.heads i := by omega
      calc
        _ = next.tape (i, s.header.heads i) := congrArg (fun z => next.tape (i,z)) pos
        _ = some (originalVirtualStoreWrite encode dummy (commands i)) :=
          (cellLaw _).trans (ite_eq_left rfl)
        _ = some (encode bit) := congrArg some (put.trans (congrArg encode bEq))
    | succ j =>
      have earlier : (b :: stacks i)[j+1]? = (stacks i)[j]? := List.getElem?_cons_succ
      have prior : (stacks i)[j]? = some bit := earlier.symm.trans hit
      have pos : next.header.heads i - ((Nat.succ j : Nat) : Int) - 1 =
          s.header.heads i - (j : Int) - 1 := by omega
      have apart : s.header.heads i - (j : Int) - 1 ≠ s.header.heads i := by omega
      calc
        _ = next.tape (i, s.header.heads i - (j : Int) - 1) :=
          congrArg (fun z => next.tape (i,z)) pos
        _ = s.tape (i, s.header.heads i - (j : Int) - 1) :=
          (cellLaw _).trans (ite_eq_right apart)
        _ = some (encode bit) := frame i j bit prior
  | pop =>
    have update : originalVirtualStoreStackNext (commands i) (stacks i) = (stacks i).tail :=
      congrArg (fun c => originalVirtualStoreStackNext c (stacks i)) op
    rw [update] at hit
    have earlier : ((stacks i).tail)[j]? = (stacks i)[j+1]? := List.getElem?_tail
    have prior : (stacks i)[j+1]? = some bit := earlier.symm.trans hit
    have headAt : next.header.heads i = s.header.heads i + (-1) :=
      headLaw.trans (congrArg (fun c => s.header.heads i + (originalVirtualStoreMotion c).offset) op)
    have pos : next.header.heads i - (j : Int) - 1 =
        s.header.heads i - ((j+1 : Nat) : Int) - 1 := by omega
    have apart : s.header.heads i - ((j+1 : Nat) : Int) - 1 ≠ s.header.heads i := by omega
    calc
      _ = next.tape (i, s.header.heads i - ((j+1 : Nat) : Int) - 1) :=
        congrArg (fun z => next.tape (i,z)) pos
      _ = s.tape (i, s.header.heads i - ((j+1 : Nat) : Int) - 1) :=
        (cellLaw _).trans (ite_eq_right apart)
      _ = some (encode bit) := frame i (j+1) bit prior
  | test =>
    have update : originalVirtualStoreStackNext (commands i) (stacks i) = stacks i :=
      congrArg (fun c => originalVirtualStoreStackNext c (stacks i)) op
    rw [update] at hit
    have headAt : next.header.heads i = s.header.heads i + 0 :=
      headLaw.trans (congrArg (fun c => s.header.heads i + (originalVirtualStoreMotion c).offset) op)
    have pos : next.header.heads i - (j : Int) - 1 =
        s.header.heads i - (j : Int) - 1 := by omega
    have apart : s.header.heads i - (j : Int) - 1 ≠ s.header.heads i := by omega
    calc
      _ = next.tape (i, s.header.heads i - (j : Int) - 1) :=
        congrArg (fun z => next.tape (i,z)) pos
      _ = s.tape (i, s.header.heads i - (j : Int) - 1) :=
        (cellLaw _).trans (ite_eq_right apart)
      _ = some (encode bit) := frame i j bit hit

private theorem original_virtual_post_pop_symbol {κ : Nat} {Sym : Type}
    (encode : Bool → Sym) (dummy : Sym) (coins : CoinTable)
    (s : ReplayState κ Unit Sym) (commands : StoreTuple κ) (xs : Fin κ → Sym)
    (stacks : Fin κ → List Bool) (frame : OriginalVirtualStoreTapeFrame encode s stacks)
    (i : Fin κ) (bit : Bool) (pop : commands i = .pop)
    (prior : (stacks i)[0]? = some bit) :
    let next := (advance (originalVirtualStoreMachine encode dummy) coins s commands xs).1
    next.tape (i,next.header.heads i) = some (encode bit) := by
  intro next
  have law : next.header.heads i =
      s.header.heads i + (originalVirtualStoreMotion (commands i)).offset := rfl
  have headAt : next.header.heads i = s.header.heads i + (-1) :=
    law.trans (congrArg (fun c => s.header.heads i + (originalVirtualStoreMotion c).offset) pop)
  have apart : next.header.heads i ≠ s.header.heads i := by omega
  have pos : next.header.heads i = s.header.heads i - ((0 : Nat) : Int) - 1 := by omega
  calc
    _ = (if next.header.heads i = s.header.heads i then
          some (originalVirtualStoreWrite encode dummy (commands i))
        else s.tape (i,next.header.heads i)) := rfl
    _ = s.tape (i,next.header.heads i) := ite_eq_right apart
    _ = s.tape (i, s.header.heads i - ((0 : Nat) : Int) - 1) :=
      congrArg (fun z => s.tape (i,z)) pos
    _ = some (encode bit) := frame i 0 bit prior

private theorem original_virtual_decode_own_bit {Sym : Type} [DecidableEq Sym]
    (encode : Bool → Sym) (distinct : encode false ≠ encode true) (bit : Bool) :
    originalVirtualDecodeBit encode (encode bit) = bit := by
  cases bit with
  | false => exact ite_eq_right distinct
  | true => exact ite_eq_left rfl

/-- One real stage from the original command word. The proof reads the
entire successor tuple once, after all writes and moves, and converts
that single exact tuple. It makes no claim about the simulator's error
law or about the real time for a pre/post interface conversion. -/
theorem original_paper_virtual_store_one_post_move_report
    {κ N : Nat} {Sym : Type} [DecidableEq Sym]
    (encode : Bool → Sym) (distinct : encode false ≠ encode true) (dummy : Sym)
    (T : Nat) (words : Fin κ → Fin N → Bool) (query : Nat → QueryTuple κ)
    (coins : CoinTable) (s : ReplayState κ Unit Sym) (stacks : Fin κ → List Bool)
    (commands : StoreTuple κ)
    (current : paperBinaryStoreCommands N T words query s.header.ordinal = some commands)
    (total : ∀ c, (s.tape c).isSome)
    (frame : OriginalVirtualStoreTapeFrame encode s stacks)
    (ready : ∀ i, (commands i = .pop ∨ commands i = .test) → stacks i ≠ []) :
    ∃ next report,
      decodeStep (originalVirtualStoreMachine encode dummy)
        (paperBinaryStoreCommands N T words query) coins s = some (next, some ()) ∧
      next.header.ordinal = s.header.ordinal + 1 ∧
      (∀ c, (next.tape c).isSome) ∧
      OriginalVirtualStoreTapeFrame encode next
        (fun i => originalVirtualStoreStackNext (commands i) (stacks i)) ∧
      scannedSymbols next = some report ∧
      originalVirtualStoreReportReply encode commands report =
        (fun i => originalVirtualStoreLogicalReply (commands i) (stacks i)) := by
  obtain ⟨xs, oldRead⟩ := original_virtual_full_before s total
  let next := (advance (originalVirtualStoreMachine encode dummy) coins s commands xs).1
  have taken :
      decodeStep (originalVirtualStoreMachine encode dummy)
        (paperBinaryStoreCommands N T words query) coins s = some (next, some ()) := by
    unfold decodeStep
    rw [current, oldRead]
    change some (advance (originalVirtualStoreMachine encode dummy) coins s commands xs) =
      some (next, some ())
    rfl
  have full : ∀ c, (next.tape c).isSome :=
    original_virtual_full_after encode dummy coins s commands xs total
  have readable (i : Fin κ) : (next.tape (i,next.header.heads i)).isSome := full _
  let report : Fin κ → Sym := fun i => (next.tape (i,next.header.heads i)).get (readable i)
  have scan : scannedSymbols next = some report := by
    unfold scannedSymbols
    exact dite_eq_left readable
  refine ⟨next, report, taken, rfl, full,
    original_virtual_store_post_frame encode dummy coins s commands xs stacks frame, scan, ?_⟩
  funext i
  cases op : commands i with
  | push _bit =>
    simp only [originalVirtualStoreReportReply, op, originalVirtualStoreLogicalReply]
  | test =>
    cases stack : stacks i with
    | nil => exact ((ready i (Or.inr op)) stack).elim
    | cons _b _bs =>
      simp only [originalVirtualStoreReportReply, op, originalVirtualStoreLogicalReply]
      rfl
  | pop =>
    cases stack : stacks i with
    | nil => exact ((ready i (Or.inl op)) stack).elim
    | cons b _bs =>
      have first : (stacks i)[0]? = some b :=
        (congrArg (fun stack : List Bool => stack[0]?) stack).trans List.getElem?_cons_zero
      have read := original_virtual_post_pop_symbol encode dummy coins s commands xs
        stacks frame i b op first
      have recovered : report i = encode b := Option.get_of_eq_some (readable i) read
      simp only [originalVirtualStoreReportReply, op, originalVirtualStoreLogicalReply, recovered]
      exact original_virtual_decode_own_bit encode distinct b

end TwoTapes.StagedDecoder
