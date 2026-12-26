module

public import TrailingOriginalLateClippedQueryAdvice

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- The output selector's separate consecutive population rows. On a
lagging input, these are not in general the rows read from the input
head's clipped advice. -/
def trailingOriginalLateOutputRows {κ : Nat} (first rows : Nat) (global : Nat → Fin κ → Nat) :
    Fin rows → Fin κ → Nat :=
  fun i => global (first + i.val)

/-- A relative output command computed from the output population
rows alone, not the actual loaded word, absolute output cut or input
cursor. Only positions inside the true child width are used. -/
def trailingOriginalLateOutputCommand {κ : Nat} (leaf rows : Nat)
    (profile : Fin rows → Fin κ → Nat) (offset : Nat) : QueryTuple κ :=
  sourceLeafCommand
    (fun row => if h : row < rows then profile ⟨row, h⟩ else fun _ => 0) 0 leaf offset

/-- These separate finite rows reproduce the actual original output
schedule at every child-relative output ordinal, including the
selected initial-quarter stages. This is a schedule identity, not an
assertion that the input head visits the same ordinals. -/
theorem trailing_original_late_output_profile_recovers_actual_schedule {κ : Nat}
    (base leaf first rows offset : Nat) (leafPos : 0 < leaf) (inside : offset < rows * leaf)
    (global : Nat → Fin κ → Nat) :
    trailingOriginalLateOutputCommand leaf rows (trailingOriginalLateOutputRows first rows global)
      offset = sourceLeafCommand global base leaf (base + first * leaf + offset) := by
  have index : base + first * leaf + offset - base = first * leaf + offset := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  have row : (first * leaf + offset) / leaf = first + offset / leaf := by
    rw [Nat.mul_comm first leaf, Nat.mul_add_div leafPos]
  have slot : (first * leaf + offset) % leaf = offset % leaf :=
    Nat.mul_add_mod' first leaf offset
  have within : offset / leaf < rows := (Nat.div_lt_iff_lt_mul leafPos).2 inside
  simp only [trailingOriginalLateOutputCommand, sourceLeafCommand, Nat.sub_zero,
    index, row, slot, dite_eq_left within, trailingOriginalLateOutputRows]

/-- The joint cost counts both genuinely distinct complete profiles,
even if they happen to overlap. Whole original leaf geometry removes
the floor from the input radius calculation. -/
theorem trailing_original_late_two_pop_profiles_field_count
    (κ w N leaf leaves cursor D rows : Nat) (leafPos : 0 < leaf) :
    κ * w * (trailingOriginalLateProfileSize N leaf leaves cursor (D * (rows * leaf)) + rows) ≤
      κ * w * (2 + (D + 1) * rows) := by
  have raw := trailing_original_late_profile_count_le N leaf leaves cursor (D * (rows * leaf))
  have divide : (D * (rows * leaf)) / leaf = D * rows := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel _ leafPos]
  rw [divide] at raw
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul, Nat.one_mul]
  omega

end TwoTapes.TrailingInput
