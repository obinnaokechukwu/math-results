module

public import TrailingOriginalChronologicalParentEntry
public import TrailingOriginalRoundedChildChart

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows TwoTapes.ReplyCutResource

/-- With words and whole outside labels fixed, the one reference
parent observation supplies a single family of finite work frames
indexed only by the paper's rounded grid keys. This does not
enumerate internal label choices or depend on their success. -/
def trailingOriginalFixedOutsideParentFrames
    {p κ N half H r : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K unit q radius : Nat) (hb : 0 < 2 * half)
    (words : Fin κ → Fin N → Bool) (initial : ReplayState p Q Sym) (v : Parent (2 * half) H)
    (outside : OutsideLabelSample (Fin κ → Fin r) (actualRateParentLocation half H hb v))
    (reference : LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v + 1)) :
    Option ((Fin p → Fin (2 * (2 * half) + 3)) → Fin p → Fin (3 * radius + 1) → Option Sym) :=
  (runTrailingToReply M
    (trailingOriginalFixedOutsideCommands T unit q words (actualRateParentLocation half H hb v)
      outside reference) coins (parentStart (2 * half) H (4 * q) N v) K (trailingInitial initial)).map
      (fun observed key => trailingOriginalParentStrip radius observed.1.work.header.heads key observed.1.work.tape)

/-- Every actually reached parent frame is in the same fixed family,
even if a particular replacement does not complete after reaching
that parent. The reference need not complete at the final horizon. -/
theorem trailing_original_actual_parent_strip_family_is_fixed_outside
    {p κ N half H r : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K unit q radius : Nat) (positive : 0 < q) (hb : 0 < 2 * half)
    (words : Fin κ → Fin N → Bool) (initial : ReplayState p Q Sym) (v : Parent (2 * half) H)
    (outside : OutsideLabelSample (Fin κ → Fin r) (actualRateParentLocation half H hb v))
    (reference inside : LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v + 1))
    {parent : TrailingState p Q Sym (StoreTuple κ)}
    {pref : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (actualParent : runTrailingToReply M
      (trailingOriginalFixedOutsideCommands T unit q words (actualRateParentLocation half H hb v)
        outside inside) coins (parentStart (2 * half) H (4 * q) N v) K (trailingInitial initial) =
          some (parent, pref)) :
    trailingOriginalFixedOutsideParentFrames M coins T K unit q radius hb words initial v outside reference =
      some (fun key => trailingOriginalParentStrip radius parent.work.header.heads key parent.work.tape) := by
  have same := trailing_original_fixed_outside_parent_cut_eq M coins T K unit q positive hb words initial v
    outside reference inside
  unfold trailingOriginalFixedOutsideParentFrames
  rw [same, actualParent, Option.map_some]

end TwoTapes.TrailingInput
