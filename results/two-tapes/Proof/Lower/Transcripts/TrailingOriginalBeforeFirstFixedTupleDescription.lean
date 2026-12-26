module

public import TrailingOriginalBeforeFirstSelectedReference
public import TrailingOriginalCappedAuthenticNoncrossing

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

/-- The before-first extra description depends on the full original data,
the fixed coins, initial state and original chosen child, not the query
labels. No description is manufactured if this reference does not finish. -/
def trailingOriginalFixedBeforeFirstTuples
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q : Nat) (words : Fin κ → Fin N → Bool) (initial : ReplayState p Q Sym)
    (v : Parent b H) (j : Fin b) :
    Option (Fin (childWidth b H (4 * q) v.1 / 64) → Fin κ → Bool) :=
  let width := childWidth b H (4 * q) v.1
  let lo := parentStart b H (4 * q) N v + j.val * width
  (runTrailingToReply M (paperBinaryStoreCommands N T words (fun _ _ => .test))
    coins (lo + width) K (trailingInitial initial)).map
    (fun result => beforeQueryActualWholeTuples lo q (width / 64) result.2)

private theorem original_early_child_end_covered {b H N : Nat}
    (leaf T : Nat) (queryWidth : b ^ H * leaf = N) (covered : N + N ≤ T)
    (v : Parent b H) (j : Fin b) :
    parentStart b H leaf N v + j.val * childWidth b H leaf v.1 +
      childWidth b H leaf v.1 ≤ T := by
  let w := childWidth b H leaf v.1
  have level : b ^ v.1.val * (b * w) = N :=
    (exact_level_query_width b H leaf v.1).trans queryWidth
  have child : j.val * w + w ≤ b * w := by
    calc
      _ = (j.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ b * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt j.isLt)
  change (N + v.2.val * (b * w)) + j.val * w + w ≤ T
  calc
    _ = N + (v.2.val * (b * w) + (j.val * w + w)) := by ac_rfl
    _ ≤ N + (v.2.val * (b * w) + b * w) :=
      Nat.add_le_add_left (Nat.add_le_add_left child _) _
    _ = N + (v.2.val + 1) * (b * w) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ N + b ^ v.1.val * (b * w) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt v.2.isLt)) _
    _ ≤ T := by rw [level]; exact covered

/-- An actual capped before-first hit is witnessed by the single fixed-query
description. Truth is still evaluated against the original labelled
source, not against the fixed reference query. -/
theorem trailing_original_capped_before_first_has_fixed_tuple_description
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (queryWidth : b ^ H * (4 * q) = N)
    (covered : N + N ≤ T) (v : Parent b H) (j : Fin b)
    (hit : trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j)
    (mode : trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .beforeFirst) :
    let query := sourceLeafCommand global N (4 * q)
    let width := childWidth b H (4 * q) v.1
    let lo := parentStart b H (4 * q) N v + j.val * width
    ∃ tuples, trailingOriginalFixedBeforeFirstTuples M coins T K q words initial v j = some tuples ∧
      tupleErrorCount tuples
        (sourceTrueSelectedTuple q (width / 64) query N lo (fun i => List.ofFn (words i))) ≤
        errorCap v.1 := by
  intro query width lo
  obtain ⟨last, rows, observed, physical⟩ := hit
  let source := paperBinaryStoreCommands N T words query
  have authentic : trailingChildConsultCase N N lo (lo + width) rows = .beforeFirst := by
    have fromRun : (runTrailingToReply M source coins T K (trailingInitial initial)).map
        (fun result => trailingChildConsultCase N N lo (lo + width) result.2) =
        some .beforeFirst := mode
    rw [show runTrailingToReply M source coins T K (trailingInitial initial) = some (last, rows)
      from observed, Option.map_some] at fromRun
    exact Option.some.inj fromRun
  have ends : lo + width ≤ T :=
    original_early_child_end_covered (4 * q) T queryWidth covered v j
  let reference : Nat → QueryTuple κ := fun _ _ => .test
  obtain ⟨mid, before, success, agree⟩ :=
    trailing_original_before_first_selected_tuples_replay_reference M coins T T K lo width q
      words query reference initial zero ends observed authentic
  refine ⟨beforeQueryActualWholeTuples lo q (width / 64) before, ?_, ?_⟩
  · change (runTrailingToReply M (paperBinaryStoreCommands N T words reference)
      coins (lo + width) K (trailingInitial initial)).map
        (fun result => beforeQueryActualWholeTuples lo q (width / 64) result.2) = _
    rw [success, Option.map_some]
  · rw [← agree]
    exact physical.1.1

end TwoTapes.TrailingInput
