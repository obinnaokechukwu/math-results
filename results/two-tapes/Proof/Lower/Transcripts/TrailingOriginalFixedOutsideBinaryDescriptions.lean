module

public import TrailingOriginalFixedOutsideParentFrames
public import TrailingOriginalLateFrameWire
public import TrailingOriginalBeforeFirstFixedTupleDescription
public import TrailingEarlyReplyWire

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows TwoTapes.ReplyCutResource

/-- One optional key reserves the all-test original early description;
a rounded key chooses only one late work frame. The fixed outside
context, words, complete original coin table, and real parent reference
are fixed across all represented inside completions. No hit filter
enters the family. -/
abbrev TrailingOriginalFixedOutsideDescriptionKey (p b : Nat) :=
  Option (Fin p → Fin (2 * b + 3))

def trailingOriginalFixedOutsideBinaryDescriptions
    {p κ N half H r β : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K unit q radius : Nat) (hb : 0 < 2 * half)
    (words : Fin κ → Fin N → Bool) (initial : ReplayState p Q Sym) (v : Parent (2 * half) H)
    (j : Fin (2 * half))
    (outside : OutsideLabelSample (Fin κ → Fin r) (actualRateParentLocation half H hb v))
    (reference : LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v + 1))
    (blank : Sym) (symbolCode : Sym → BitVec β) :
    TrailingOriginalFixedOutsideDescriptionKey p (2 * half) → Option (List Bool)
  | none =>
    (trailingOriginalFixedBeforeFirstTuples M coins T K q words initial v j).map earlyReplyDescription
  | some key =>
    (trailingOriginalFixedOutsideParentFrames M coins T K unit q radius hb words initial v outside reference).map
      (fun frames => trailingOriginalWriteLateFrame symbolCode (fun i k => (frames key i k).getD blank))

theorem trailing_original_fixed_outside_binary_family_before
    {p κ N half H r β : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K unit q radius : Nat) (hb : 0 < 2 * half)
    (words : Fin κ → Fin N → Bool) (initial : ReplayState p Q Sym) (v : Parent (2 * half) H)
    (j : Fin (2 * half))
    (outside : OutsideLabelSample (Fin κ → Fin r) (actualRateParentLocation half H hb v))
    (reference : LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v + 1))
    (blank : Sym) (symbolCode : Sym → BitVec β) :
    trailingOriginalFixedOutsideBinaryDescriptions M coins T K unit q radius hb words initial v j
      outside reference blank symbolCode none =
      (trailingOriginalFixedBeforeFirstTuples M coins T K q words initial v j).map earlyReplyDescription := by
  rfl

/-- Every actual late packet's description is exactly the same key's
member of the fixed family, even if the reference did not complete the
full horizon. The two coordinate conventions differ only in the order
of the same integer addition, not in the measured tape position. -/
theorem trailing_original_fixed_outside_binary_family_after
    {p κ N half H r β : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K unit q radius : Nat) (positive : 0 < q) (hb : 0 < 2 * half)
    (words : Fin κ → Fin N → Bool) (initial : ReplayState p Q Sym) (v : Parent (2 * half) H)
    (j : Fin (2 * half))
    (outside : OutsideLabelSample (Fin κ → Fin r) (actualRateParentLocation half H hb v))
    (reference inside : LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v + 1))
    (blank : Sym) (symbolCode : Sym → BitVec β) (key : Fin p → Fin (2 * (2 * half) + 3))
    {parent : TrailingState p Q Sym (StoreTuple κ)}
    {pref : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (actualParent : runTrailingToReply M
      (trailingOriginalFixedOutsideCommands T unit q words (actualRateParentLocation half H hb v)
        outside inside) coins (parentStart (2 * half) H (4 * q) N v) K (trailingInitial initial) =
          some (parent, pref)) :
    let origin (i : Fin p) := trailingOriginalStripLeft (b := 2 * half) radius (parent.work.header.heads i) (key i)
    let actualFrame (i : Fin p) (k : Fin (3 * radius + 1)) :=
      (parent.work.tape (i, (k.val : Int) + origin i)).getD blank
    trailingOriginalFixedOutsideBinaryDescriptions M coins T K unit q radius hb words initial v j
      outside reference blank symbolCode (some key) = some (trailingOriginalWriteLateFrame symbolCode actualFrame) := by
  intro origin actualFrame
  have common := trailing_original_actual_parent_strip_family_is_fixed_outside M coins T K unit q radius
    positive hb words initial v outside reference inside actualParent
  unfold trailingOriginalFixedOutsideBinaryDescriptions
  rw [common]
  change some (trailingOriginalWriteLateFrame symbolCode
    (fun i k => (trailingOriginalParentStrip radius parent.work.header.heads key parent.work.tape i k).getD blank)) =
    some (trailingOriginalWriteLateFrame symbolCode actualFrame)
  apply congrArg (fun framed => some (trailingOriginalWriteLateFrame symbolCode framed))
  funext i k
  change (parent.work.tape (i, origin i + (k.val : Int))).getD blank =
    (parent.work.tape (i, (k.val : Int) + origin i)).getD blank
  rw [Int.add_comm]

end TwoTapes.TrailingInput
