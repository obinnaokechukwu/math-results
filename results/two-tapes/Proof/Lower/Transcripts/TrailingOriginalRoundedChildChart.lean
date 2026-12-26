module

public import TrailingOriginalWorkHeadDistance

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- Grid keys are rounded relative to the true parent-entry head.
The bias is b+1; the stated finite key set is the paper's 2b+3. -/
def trailingOriginalStripLeft {b : Nat} (radius : Nat) (origin : Int) (key : Fin (2 * b + 3)) : Int :=
  origin + ((key.val : Int) - (b : Int) - 1) * (radius : Int) - (radius : Int)

/-- The parent frame exposes only the finite interval, in its relative
order, for each physical work tape. Alphabet serialization is a later
step. The keys do not include any absolute tape address. -/
def trailingOriginalParentStrip {p b : Nat} {Sym : Type} (radius : Nat)
    (origin : Fin p → Int) (key : Fin p → Fin (2 * b + 3)) (parentTape : TapeView p Sym) :
    Fin p → Fin (3 * radius + 1) → Option Sym :=
  fun i offset => parentTape (i, trailingOriginalStripLeft (b := b) radius (origin i) (key i) + (offset.val : Int))

/-- Exact Euclidean flooring, including negative relative coordinates. -/
theorem trailing_original_relative_rounding_key (b radius : Nat) (positive : 0 < radius)
    (origin entry : Int) (low : origin - (b : Int) * (radius : Int) ≤ entry)
    (high : entry ≤ origin + (b : Int) * (radius : Int)) :
    ∃ key : Fin (2 * b + 3),
      trailingOriginalStripLeft (b := b) radius origin key + (radius : Int) ≤ entry ∧
      entry < trailingOriginalStripLeft (b := b) radius origin key + 2 * (radius : Int) := by
  let rad : Int := radius
  let disp := entry - origin
  let quotient := disp / rad
  have radPos : 0 < rad := by dsimp only [rad]; omega
  have qlow : -(b : Int) ≤ quotient := by
    apply (Int.le_ediv_iff_mul_le radPos).mpr
    rw [Int.neg_mul]
    dsimp only [rad, disp]
    omega
  have qhigh : quotient < (b : Int) + 1 := by
    apply (Int.ediv_lt_iff_lt_mul radPos).mpr
    rw [Int.add_mul, Int.one_mul]
    dsimp only [rad, disp]
    omega
  let bias := quotient + (b : Int) + 1
  have biasNonneg : 0 ≤ bias := by dsimp only [bias]; omega
  have keyBound : bias.toNat < 2 * b + 3 :=
    (Int.toNat_lt biasNonneg).mpr (by dsimp only [bias]; omega)
  let key : Fin (2 * b + 3) := ⟨bias.toNat, keyBound⟩
  refine ⟨key, ?_⟩
  have decoded : (key.val : Int) - (b : Int) - 1 = quotient := by
    change (bias.toNat : Int) - (b : Int) - 1 = quotient
    rw [Int.toNat_of_nonneg biasNonneg]
    dsimp only [bias]
    omega
  have remLow := Int.emod_nonneg disp (Int.ne_of_gt radPos)
  have remHigh := Int.emod_lt_of_pos disp radPos
  have exactSplit : quotient * rad + disp % rad = entry - origin := Int.ediv_mul_add_emod disp rad
  unfold trailingOriginalStripLeft
  rw [decoded]
  change origin + quotient * rad - rad + rad ≤ entry ∧
    entry < origin + quotient * rad - rad + 2 * rad
  omega

/-- On two actual original consecutive measured segments with the
same intervening state, the parent-frame strip of length 3R+1 covers
every scanned child cell and its exact entering head. Actual reads
are present in the genuine child-entry tape. The proof uses only
bR earlier ticks and R child ticks, not a supplied covering chart. -/
theorem trailing_original_actual_child_has_parent_relative_chart
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (b radius mid hi beforeFuel childFuel : Nat) (positive : 0 < radius)
    {parent child finish : TrailingState p Q Sym Cmd}
    {earlier body : List (TrailingReport p Cmd Reply)}
    (before : runTrailingToReply M source coins mid beforeFuel parent = some (child, earlier))
    (emitted : runTrailingToReply M source coins hi childFuel child = some (finish, body))
    (beforeBudget : earlier.length ≤ b * radius) (bodyBudget : body.length ≤ radius) :
    ∃ key : Fin p → Fin (2 * b + 3),
      (∀ i : Fin p, ∃ offset : Fin (3 * radius + 1),
        child.work.header.heads i =
          trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (key i) + (offset.val : Int)) ∧
      (∀ report ∈ body, ∀ i : Fin p, ∃ offset : Fin (3 * radius + 1),
        report.workHeadsBefore i =
          trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (key i) + (offset.val : Int) ∧
        (child.work.tape (i, report.workHeadsBefore i)).isSome = true) := by
  classical
  have beforeFacts :=
    trailing_original_observed_work_distance_and_entry_symbols M source coins mid beforeFuel before
  have bodyFacts :=
    trailing_original_observed_work_distance_and_entry_symbols M source coins hi childFuel emitted
  have beforeZ : (earlier.length : Int) ≤ (b : Int) * (radius : Int) := by
    simpa only [Int.natCast_mul] using (Int.ofNat_le.mpr beforeBudget)
  have bodyZ : (body.length : Int) ≤ (radius : Int) := Int.ofNat_le.mpr bodyBudget
  have each (i : Fin p) := beforeFacts.1 i
  have boxes (i : Fin p) :=
    trailing_original_relative_rounding_key b radius positive (parent.work.header.heads i)
      (child.work.header.heads i) (by have found := each i; omega) (by have found := each i; omega)
  let keys (i : Fin p) := Classical.choose (boxes i)
  have localRoom (i : Fin p) := Classical.choose_spec (boxes i)
  have place (i : Fin p) (x : Int)
      (lo : trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (keys i) ≤ x)
      (hi' : x ≤ trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (keys i) +
        3 * (radius : Int)) :
      ∃ offset : Fin (3 * radius + 1),
        x = trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (keys i) +
          (offset.val : Int) := by
    let δ := x - trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (keys i)
    have nonneg : 0 ≤ δ := by dsimp only [δ]; omega
    have limit : δ.toNat < 3 * radius + 1 := (Int.toNat_lt nonneg).mpr (by dsimp only [δ]; omega)
    refine ⟨⟨δ.toNat, limit⟩, ?_⟩
    change x = trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (keys i) + (δ.toNat : Int)
    rw [Int.toNat_of_nonneg nonneg]
    dsimp only [δ]
    omega
  refine ⟨keys, ?_, ?_⟩
  · intro i
    have room : trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (keys i) +
        (radius : Int) ≤ child.work.header.heads i ∧
        child.work.header.heads i <
          trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (keys i) + 2 * (radius : Int) :=
      localRoom i
    exact place i _ (by omega) (by omega)
  · intro report member i
    have room : trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (keys i) +
        (radius : Int) ≤ child.work.header.heads i ∧
        child.work.header.heads i <
          trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (keys i) + 2 * (radius : Int) :=
      localRoom i
    have seen := bodyFacts.2 report member i
    obtain ⟨offset, value⟩ := place i (report.workHeadsBefore i) (by omega) (by omega)
    exact ⟨offset, value, seen.1⟩

end TwoTapes.TrailingInput
