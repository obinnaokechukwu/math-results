module

public import Init.Data.Rat.Lemmas
public import TrailingSerialCappedChargePrefixTotal

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder FairPrefixMasks

/-- Exact uniform finite-bit mean of actual capped physical transitions.
The runner starts reading at offset zero, so K bits suffice at cap K. -/
def serialClippedRuntimeMeanRat
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply)
    (source : CommandSchedule Cmd) (cut K : Nat) (s : TrailingState p Q Sym Cmd) : Rat :=
  mkRat (Int.ofNat (sumPrefix K (fun x =>
    match runTrailingSerialToReply M source x cut K 0 s with
    | none => K
    | some out => out.2.length))) (2^K)

/-- A list of finitely many observed inputs suffices to fix one input
witness for all rational cuts strictly below the same lower bound. The
means and runtime cap remain those of the original physical runner. -/
theorem serialClippedRuntimeMeanRat_fixed_word_below
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (cut : Nat)
    (s : TrailingState p Q Sym Cmd) (words : List (CommandSchedule Cmd)) (bound : Rat)
    (witness : ∀ r : Rat, r < bound → ∃ x ∈ words, ∃ K,
      r < serialClippedRuntimeMeanRat M x cut K s) :
    ∃ x ∈ words, ∀ r : Rat, r < bound → ∃ K,
      r < serialClippedRuntimeMeanRat M x cut K s := by
  classical
  apply Classical.byContradiction
  intro allFail
  have failure (x : CommandSchedule Cmd) (hx : x ∈ words) :
      ∃ r : Rat, r < bound ∧ ∀ K, serialClippedRuntimeMeanRat M x cut K s ≤ r := by
    have fails : ¬ (∀ r : Rat, r < bound → ∃ K,
        r < serialClippedRuntimeMeanRat M x cut K s) := fun h =>
      allFail ⟨x,hx,h⟩
    obtain ⟨r, bad⟩ := Classical.not_forall.mp fails
    have below : r < bound := by
      apply Classical.byContradiction
      intro notBelow
      exact bad (fun h => (notBelow h).elim)
    exact ⟨r,below,fun K => Rat.not_lt.mp (fun hit => bad (fun _ => ⟨K,hit⟩))⟩
  have uniform (ws : List (CommandSchedule Cmd)) (sub : ∀ x ∈ ws, x ∈ words) :
      ∃ r : Rat, r < bound ∧ ∀ x ∈ ws, ∀ K,
        serialClippedRuntimeMeanRat M x cut K s ≤ r := by
    induction ws with
    | nil =>
        have below : bound - 1 < bound :=
          Rat.sub_lt_iff.mpr (by
            simpa only [Rat.add_zero] using
              (Rat.add_lt_add_left.mpr (show (0 : Rat) < 1 from by decide) :
                bound + 0 < bound + 1))
        exact ⟨bound-1,below,fun _ hx => (List.not_mem_nil hx).elim⟩
    | cons x xs ih =>
        obtain ⟨r, hr, wx⟩ := failure x (sub x (List.mem_cons_self))
        obtain ⟨t, ht, wtail⟩ := ih (fun y hy => sub y (List.mem_cons_of_mem x hy))
        rcases Rat.le_total (a := r) (b := t) with le | le
        · refine ⟨t,ht,?_⟩
          intro y hy K
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Rat.le_trans (wx K) le
          · exact wtail y hy K
        · refine ⟨r,hr,?_⟩
          intro y hy K
          rcases List.mem_cons.mp hy with rfl | hy
          · exact wx K
          · exact Rat.le_trans (wtail y hy K) le
  obtain ⟨r, below, none⟩ := uniform words (fun _ h => h)
  obtain ⟨x,hx,K,above⟩ := witness r below
  exact Rat.not_lt.mpr (none x hx K) above

end TwoTapes.TrailingInput
