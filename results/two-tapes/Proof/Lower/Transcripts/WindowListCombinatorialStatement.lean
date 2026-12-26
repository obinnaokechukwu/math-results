module

public import WindowBits

import FiniteWindowFactors
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# The resource-independent finite event for the window-list estimate

All cutoffs are Nat here; the manuscript specializes them using exact floors
of nonnegative reals, with its exact integer list length. No analytic bound is
claimed here. The theorem is the purely finite counting union.
-/

namespace TwoTapes.WindowList

open scoped BigOperators

/-- Finite integer cutoffs for a set of distinct scales. The paper's instances
are floors of the description, advice and disagreement limits, and its
integer length C₂D for the forbidden list. -/
structure Cutoffs (scales : Finset Nat) where
  desc : ↥scales → Nat
  advice : ↥scales → Nat
  errors : ↥scales → Nat
  listLength : Nat

/-- A decoder has no data word or proposed start input. Each advice
can choose a different valid embedding through the returned Guess. -/
abbrev FiniteDecoder (κ : Nat) {scales : Finset Nat} (c : Cutoffs scales) :=
  (m : ↥scales) → Fin κ → BoundedWord (c.desc m) → BoundedWord (c.advice m) →
    Option (Guess (m.val / 16) (m.val / 64))

/-- The fixed-description match bank is a union over all allowed advice. -/
def acceptsWindow {κ : Nat} {scales : Finset Nat} {c : Cutoffs scales}
    (decode : FiniteDecoder κ c) (m : ↥scales) (i : Fin κ) (W : BoundedWord (c.desc m))
    (w : Bits (m.val / 16)) : Prop :=
  ∃ (z : BoundedWord (c.advice m)) (g : Guess (m.val / 16) (m.val / 64)),
    decode m i W z = some g ∧ g.disagreements w ≤ c.errors m

/-- The event chooses the scale, coordinate, description and ordered list.
Every window chooses its own advice inside its own match. -/
def finiteBadData {κ N : Nat} {scales : Finset Nat} {c : Cutoffs scales}
    (decode : FiniteDecoder κ c) (x : Fin κ → Bits N) : Prop :=
  ∃ (m : ↥scales) (i : Fin κ) (W : BoundedWord (c.desc m)),
    ∃ a : Fin c.listLength → WindowStart N (m.val / 16),
      DisjointWindows a ∧ ∀ j, acceptsWindow decode m i W (window (a j) (x i))

/-- Integer union over actual descriptions and disjoint starts. For a listed
scale, the two completion factors count respectively the coordinates outside
all windows of the selected word and all other data words. This is not the
analytic tail on a match bank or the paper's final exceptional estimate. -/
theorem finite_bad_event_union_card {κ N : Nat} {scales : Finset Nat}
    (c : Cutoffs scales) (decode : FiniteDecoder κ c) :
    countWhere (finiteBadData (N := N) decode) ≤
      ∑ m : ↥scales, ∑ i : Fin κ, ∑ W : BoundedWord (c.desc m),
        countWhere (fun a : Fin c.listLength → WindowStart N (m.val / 16) =>
          DisjointWindows a) *
        (countWhere (acceptsWindow decode m i W)) ^ c.listLength *
        2 ^ (N - c.listLength * (m.val / 16)) * 2 ^ ((κ - 1) * N) := by
  classical
  let Starts (m : ↥scales) :=
    {a : Fin c.listLength → WindowStart N (m.val / 16) // DisjointWindows a}
  let E (m : ↥scales) (i : Fin κ) (W : BoundedWord (c.desc m))
      (a : Starts m) (x : Fin κ → Bits N) : Prop :=
    ∀ j, acceptsWindow decode m i W (window (a.val j) (x i))
  let WEvent (m : ↥scales) (i : Fin κ) (W : BoundedWord (c.desc m))
      (x : Fin κ → Bits N) : Prop := ∃ a : Starts m, E m i W a x
  let IEvent (m : ↥scales) (i : Fin κ) (x : Fin κ → Bits N) : Prop :=
    ∃ W : BoundedWord (c.desc m), WEvent m i W x
  let MEvent (m : ↥scales) (x : Fin κ → Bits N) : Prop :=
    ∃ i : Fin κ, IEvent m i x
  let rhs (m : ↥scales) (i : Fin κ) (W : BoundedWord (c.desc m)) : Nat :=
    countWhere (fun a : Fin c.listLength → WindowStart N (m.val / 16) =>
      DisjointWindows a) *
    (countWhere (acceptsWindow decode m i W)) ^ c.listLength *
    2 ^ (N - c.listLength * (m.val / 16)) * 2 ^ ((κ - 1) * N)
  have hBad (x : Fin κ → Bits N) :
      finiteBadData decode x ↔ ∃ m, MEvent m x := by
    constructor
    · rintro ⟨m,i,W,a,ha,he⟩
      exact ⟨m,i,W,⟨a,ha⟩,he⟩
    · rintro ⟨m,i,W,a,he⟩
      exact ⟨m,i,W,a.val,a.property,he⟩
  have hW (m : ↥scales) (i : Fin κ) (W : BoundedWord (c.desc m)) :
      countWhere (WEvent m i W) ≤ rhs m i W := by
    let bank := acceptsWindow decode m i W
    let C :=
      (countWhere bank) ^ c.listLength *
        2 ^ (N - c.listLength * (m.val / 16)) * 2 ^ ((κ - 1) * N)
    have ha (a : Starts m) : countWhere (E m i W a) = C := by
      let row (w : Bits N) := ∀ j, bank (window (a.val j) w)
      change countWhere (fun x : Fin κ → Bits N => row (x i)) = C
      have hrow := count_window_bank a.val a.property bank
      change countWhere row =
        (countWhere bank) ^ c.listLength * 2 ^ (N - c.listLength * (m.val / 16)) at hrow
      rw [count_one_word i row, hrow]
    have hStarts : Fintype.card (Starts m) =
        countWhere (fun a : Fin c.listLength → WindowStart N (m.val / 16) =>
          DisjointWindows a) := (countWhere_eq_card _ _).symm
    calc
      _ ≤ ∑ a : Starts m, countWhere (E m i W a) := countWhere_exists_le (E m i W)
      _ = Fintype.card (Starts m) * C := by
        simp only [ha, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
      _ = _ := by
        rw [hStarts]
        dsimp [C, bank, rhs]
        ac_rfl
  have hI (m : ↥scales) (i : Fin κ) :
      countWhere (IEvent m i) ≤ ∑ W : BoundedWord (c.desc m), rhs m i W := calc
    _ ≤ ∑ W : BoundedWord (c.desc m), countWhere (WEvent m i W) :=
      countWhere_exists_le (WEvent m i)
    _ ≤ _ := Finset.sum_le_sum fun W _ => hW m i W
  have hM (m : ↥scales) :
      countWhere (MEvent m) ≤ ∑ i : Fin κ, ∑ W : BoundedWord (c.desc m), rhs m i W := calc
    _ ≤ ∑ i : Fin κ, countWhere (IEvent m i) := countWhere_exists_le (IEvent m)
    _ ≤ _ := Finset.sum_le_sum fun i _ => hI m i
  change countWhere (finiteBadData (N := N) decode) ≤
    ∑ m : ↥scales, ∑ i : Fin κ, ∑ W : BoundedWord (c.desc m), rhs m i W
  calc
    _ = countWhere (fun x => ∃ m, MEvent m x) := countWhere_congr hBad
    _ ≤ ∑ m : ↥scales, countWhere (MEvent m) := countWhere_exists_le MEvent
    _ ≤ _ := Finset.sum_le_sum fun m _ => hM m

end TwoTapes.WindowList
