module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card

/-! # Cube cells, manuscript §2
Cells fix coordinates or leave them free; disjoint cells have a fixed-bit
disagreement, which is the mechanism supplying colors to every other cell.
The greedy line schedule remains separate from these geometric lemmas. -/

@[expose] public section

namespace DoubleCritical.Cube

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Cell (n : ℕ) := Fin n → Option Bool

def Matches {n : ℕ} (C : Cell n) (x : Word n) : Prop :=
  ∀ i b, C i = some b → x i = b

def Disjoint {n : ℕ} (C D : Cell n) : Prop :=
  ¬ ∃ x : Word n, Matches C x ∧ Matches D x

def fixedConflict {n : ℕ} (C D : Cell n) : Prop :=
  ∃ i b c, C i = some b ∧ D i = some c ∧ b ≠ c

theorem matches_exists {n : ℕ} (C : Cell n) : ∃ x, Matches C x := by
  refine ⟨fun i => (C i).getD false, ?_⟩
  intro i b h
  simp [h]

/-- If no coordinate has conflicting fixed bits, choose the bit of the
first cell when fixed and otherwise that of the second. -/
theorem common_word_of_no_conflict {n : ℕ} (C D : Cell n)
    (h : ¬ fixedConflict C D) :
    ∃ x : Word n, Matches C x ∧ Matches D x := by
  let x : Word n := fun i => (C i).getD ((D i).getD false)
  refine ⟨x, ?_, ?_⟩
  · intro i b hb
    simp [x, hb]
  · intro i c hc
    cases he : C i with
    | none => simp [x, he, hc]
    | some b =>
      have hbc : b = c := by
        by_contra hn
        exact h ⟨i, b, c, he, hc, hn⟩
      simp [x, he, hbc]

theorem disjoint_iff_conflict {n : ℕ} (C D : Cell n) :
    Disjoint C D ↔ fixedConflict C D := by
  constructor
  · intro h
    by_contra hc
    exact h (common_word_of_no_conflict C D hc)
  · rintro ⟨i, b, c, hb, hc, hne⟩ ⟨x, hx, hy⟩
    exact hne ((hx i b hb).symm.trans (hy i c hc))

def point {n : ℕ} (x : Word n) : Cell n := fun i => some (x i)

def line {n : ℕ} (i : Fin n) (x : Word n) : Cell n :=
  fun j => if j = i then none else some (x j)

theorem matches_point_iff {n : ℕ} (x y : Word n) :
    Matches (point x) y ↔ y = x := by
  constructor
  · intro h
    funext i
    exact h i (x i) rfl
  · rintro rfl i b hb
    exact Option.some.inj hb

theorem matches_line_iff {n : ℕ} (i : Fin n) (x y : Word n) :
    Matches (line i x) y ↔ ∀ j, j ≠ i → y j = x j := by
  constructor
  · intro h j hj
    exact h j (x j) (by simp [line, hj])
  · intro h j b hb
    by_cases he : j = i
    · simp [line, he] at hb
    · exact (h j he).trans (Option.some.inj (by simpa [line, he] using hb))

theorem line_matches_self {n : ℕ} (i : Fin n) (x : Word n) :
    Matches (line i x) x :=
  (matches_line_iff i x x).mpr (fun _ _ => rfl)

theorem line_eq_of_matches {n : ℕ} (i : Fin n) (x y : Word n)
    (h : Matches (line i x) y) : line i x = line i y := by
  funext j
  by_cases hj : j = i
  · simp [line, hj]
  · simp [line, hj, (matches_line_iff i x y).mp h j hj]

/-- A line has exactly its two words, with the varying bit specified.
This is a bijective description, independent of the cube's dimension. -/
def lineWord {n : ℕ} (i : Fin n) (x : Word n) (b : Bool) : Word n :=
  fun j => if j = i then b else x j

theorem lineWord_matches {n : ℕ} (i : Fin n) (x : Word n) (b : Bool) :
    Matches (line i x) (lineWord i x b) :=
  (matches_line_iff i x _).mpr (fun j hj => by simp [lineWord, hj])

theorem matches_lineWord {n : ℕ} (i : Fin n) (x y : Word n)
    (h : Matches (line i x) y) : y = lineWord i x (y i) := by
  funext j
  by_cases hj : j = i
  · simp [lineWord, hj]
  · simpa [lineWord, hj] using (matches_line_iff i x y).mp h j hj

theorem lineWord_injective {n : ℕ} (i : Fin n) (x : Word n) :
    Function.Injective (lineWord i x) := by
  intro b c h
  have hi := congrFun h i
  simpa [lineWord] using hi

/-- Every prior line intersects at most two distinct lines of a given
direction: the sole lines through its two words. -/
theorem intersecting_line_eq_one_of_two {n : ℕ} (i j : Fin n)
    (x y : Word n) (h : ¬ Disjoint (line i x) (line j y)) :
    line i x = line i (lineWord j y false) ∨
    line i x = line i (lineWord j y true) := by
  classical
  obtain ⟨z, hz, hw⟩ : ∃ z, Matches (line i x) z ∧ Matches (line j y) z :=
    Classical.not_not.mp h
  have he := matches_lineWord j y z hw
  cases hb : z j with
  | false =>
    left
    exact (line_eq_of_matches i x z hz).trans (congrArg (line i) (by simpa [hb] using he))
  | true =>
    right
    exact (line_eq_of_matches i x z hz).trans (congrArg (line i) (by simpa [hb] using he))

end DoubleCritical.Cube
