module

public import TrailingOriginalPaperPhysicalPrePort

@[expose] public section

/-! Exact finite retraction for the added original port control:
two mode bits, the existing Q code, and exactly two bits per actually
held original store command. The physical work alphabet is unchanged. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

def originalPaperPortStoreOpCode : StoreOp → BitVec 2
  | .push false => 0#2
  | .push true => 1#2
  | .pop => 2#2
  | .test => 3#2

def originalPaperPortReadStoreOpCode (x : BitVec 2) : StoreOp :=
  if x = 0#2 then .push false else
  if x = 1#2 then .push true else
  if x = 2#2 then .pop else .test

def originalPaperPortStoreTupleCode : (n : Nat) → StoreTuple n → BitVec (2*n)
  | 0, _ => 0#0
  | n+1, cmds =>
    originalPaperPortStoreTupleCode n (fun i => cmds i.succ) ++
      originalPaperPortStoreOpCode (cmds 0)

def originalPaperPortReadStoreTupleCode : (n : Nat) → BitVec (2*n) → StoreTuple n
  | 0, _ => Fin.elim0
  | n+1, bits =>
    Fin.cases (originalPaperPortReadStoreOpCode (bits.extractLsb' 0 2))
      (originalPaperPortReadStoreTupleCode n (bits.extractLsb' 2 (2*n)))

def originalPaperPortControlCode {κ c : Nat} {Q : Type}
    (code : Q → BitVec c) : OriginalPaperStorePortPhase Q κ → BitVec ((c+2)+2*κ)
  | .boot q => (code q ++ 0#2) ++ BitVec.ofNat (2*κ) 0
  | .inputReady q => (code q ++ 1#2) ++ BitVec.ofNat (2*κ) 0
  | .working q held => (code q ++ 2#2) ++ originalPaperPortStoreTupleCode κ held

def originalPaperPortDecodePhase {κ : Nat} {Q : Type}
    (tag : BitVec 2) (q : Q) (held : StoreTuple κ) : Option (OriginalPaperStorePortPhase Q κ) :=
  if tag = 0#2 then some (.boot q)
  else if tag = 1#2 then some (.inputReady q)
  else if tag = 2#2 then some (.working q held)
  else none

def originalPaperPortReadControlCode {κ c : Nat} {Q : Type}
    (read : BitVec c → Option Q) (bits : BitVec ((c+2)+2*κ)) :
    Option (OriginalPaperStorePortPhase Q κ) :=
  let phasePrefix := bits.extractLsb' (2*κ) (c+2)
  match read (phasePrefix.extractLsb' 2 c) with
  | none => none
  | some q =>
    originalPaperPortDecodePhase (phasePrefix.extractLsb' 0 2) q
      (originalPaperPortReadStoreTupleCode κ (bits.extractLsb' 0 (2*κ)))

/-- The four genuine original commands have exactly two bits, with
no classification of success, randomness or transcript attached. -/
theorem original_paper_port_store_op_codec_inverse (cmd : StoreOp) :
    originalPaperPortReadStoreOpCode (originalPaperPortStoreOpCode cmd) = cmd := by
  cases cmd with
  | push b => cases b <;> rfl
  | pop => rfl
  | test => rfl

/-- The genuine held tuple is restored coordinate by coordinate,
including the empty tuple. -/
theorem original_paper_port_store_tuple_codec_inverse (n : Nat) (cmds : StoreTuple n) :
    originalPaperPortReadStoreTupleCode n (originalPaperPortStoreTupleCode n cmds) = cmds := by
  induction n with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      simp only [originalPaperPortReadStoreTupleCode, originalPaperPortStoreTupleCode,
        BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right,
        original_paper_port_store_op_codec_inverse, ih]
      funext i
      refine Fin.cases (motive := fun j =>
        Fin.cases (cmds 0) (fun t => cmds t.succ) j = cmds j) ?_ ?_ i
      · rfl
      · intro j
        rfl

/-- The exact physical adapter reuses the already specified raw
control codec and stores only its phase and the current literal
command tuple. The finite width is independent of horizon and bits. -/
theorem original_paper_port_control_codec_inverse {κ c : Nat} {Q : Type}
    (code : Q → BitVec c) (read : BitVec c → Option Q)
    (inverse : ∀ x, read (code x) = some x)
    (state : OriginalPaperStorePortPhase Q κ) :
    originalPaperPortReadControlCode read (originalPaperPortControlCode code state) = some state := by
  have decode (q : Q) (tag : BitVec 2) (contents : BitVec (2*κ)) :
      originalPaperPortReadControlCode read ((code q ++ tag) ++ contents) =
      originalPaperPortDecodePhase tag q (originalPaperPortReadStoreTupleCode κ contents) := by
    simp only [originalPaperPortReadControlCode, BitVec.extractLsb'_append_eq_left,
      BitVec.extractLsb'_append_eq_right, inverse]
  cases state with
  | boot q => exact (decode q 0#2 (BitVec.ofNat (2*κ) 0)).trans rfl
  | inputReady q => exact (decode q 1#2 (BitVec.ofNat (2*κ) 0)).trans rfl
  | working q held =>
      refine (decode q 2#2 (originalPaperPortStoreTupleCode κ held)).trans ?_
      exact congrArg (fun commands : StoreTuple κ =>
        some (OriginalPaperStorePortPhase.working q commands))
        (original_paper_port_store_tuple_codec_inverse κ held)

end TwoTapes.TrailingInput
