module

public import DoubleCritical.CubeCells
public import Mathlib.Data.Fintype.BigOperators

/-! # The finite supply of reserved lines (§2, equation (3)).
The forbidden choices are obtained from the two words on each previous
line. No enumeration of the cube is required in the proof. -/

@[expose] public section

namespace DoubleCritical.Cube

abbrev FixedWord {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i} → Bool

def restrictWord {n : ℕ} (i : Fin n) (x : Word n) : FixedWord i :=
  fun j => x j.val

def extendWord {n : ℕ} (i : Fin n) (x : FixedWord i) : Word n :=
  fun j => if h : j = i then false else x ⟨j, h⟩

theorem restrict_extend {n : ℕ} (i : Fin n) (x : FixedWord i) :
    restrictWord i (extendWord i x) = x := by
  funext j
  simp [restrictWord, extendWord, j.property]

theorem eq_restrict_of_line_eq {n : ℕ} (i : Fin n) (x y : Word n)
    (h : line i x = line i y) : restrictWord i x = restrictWord i y := by
  funext j
  have h' := congrFun h j.val
  simpa [line, restrictWord, j.property] using h'

theorem fixedWord_card {n : ℕ} (i : Fin n) :
    Fintype.card (FixedWord i) = 2 ^ (n - 1) := by
  classical
  let e : {j : Fin n // j = i} ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨i, rfl⟩
    left_inv := fun j => Subtype.ext j.property.symm
    right_inv := fun _ => rfl }
  have h : Fintype.card {j : Fin n // j = i} = 1 := by
    simp
  have h' := Fintype.card_subtype_compl (fun j : Fin n => j = i)
  rw [h, Fintype.card_fin] at h'
  rw [Fintype.card_fun, h']
  simp

abbrev LineSpec (n : ℕ) := Fin n × Word n

noncomputable def badPair {n : ℕ} (i : Fin n) (s : LineSpec n) : Finset (FixedWord i) := by
  classical
  exact {restrictWord i (lineWord s.1 s.2 false), restrictWord i (lineWord s.1 s.2 true)}

noncomputable def badChoices {n : ℕ} (i : Fin n) : List (LineSpec n) → Finset (FixedWord i)
  | [] => ∅
  | s :: ss => by
    classical
    exact badPair i s ∪ badChoices i ss

theorem badChoices_card_le {n : ℕ} (i : Fin n) (ss : List (LineSpec n)) :
    (badChoices i ss).card ≤ 2 * ss.length := by
  classical
  induction ss with
  | nil => simp [badChoices]
  | cons s ss ih =>
    have hb : (badPair i s).card ≤ 2 := Finset.card_le_two
    have hu := Finset.card_union_le (badPair i s) (badChoices i ss)
    simp only [badChoices, List.length_cons]
    omega

theorem mem_badChoices {n : ℕ} (i : Fin n) (ss : List (LineSpec n))
    (s : LineSpec n) (h : s ∈ ss) {x : FixedWord i} (hx : x ∈ badPair i s) :
    x ∈ badChoices i ss := by
  classical
  induction ss with
  | nil => simp at h
  | cons a ss ih =>
    rw [List.mem_cons] at h
    rcases h with h | h
    · subst s
      exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (ih h)

theorem intersects_mem_badPair {n : ℕ} (i : Fin n) (x : FixedWord i)
    (s : LineSpec n)
    (h : ¬ Disjoint (line i (extendWord i x)) (line s.1 s.2)) :
    x ∈ badPair i s := by
  classical
  obtain h | h := intersecting_line_eq_one_of_two i s.1 (extendWord i x) s.2 h
  · have he := eq_restrict_of_line_eq i _ _ h
    rw [restrict_extend] at he
    simp [badPair, he]
  · have he := eq_restrict_of_line_eq i _ _ h
    rw [restrict_extend] at he
    simp [badPair, he]

/-- If the number of already reserved lines is below half the available
directional lines, a new line exists disjoint from every reserved one. -/
theorem exists_fresh_line {n : ℕ} (i : Fin n) (ss : List (LineSpec n))
    (h : 2 * ss.length < 2 ^ (n - 1)) :
    ∃ x : Word n, ∀ s ∈ ss, Disjoint (line i x) (line s.1 s.2) := by
  classical
  have hc : (badChoices i ss).card < (Finset.univ : Finset (FixedWord i)).card := by
    rw [Finset.card_univ, fixedWord_card i]
    exact (badChoices_card_le i ss).trans_lt h
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨extendWord i x, ?_⟩
  intro s hs
  by_contra hn
  exact hx (mem_badChoices i ss s hs (intersects_mem_badPair i x s hn))

end DoubleCritical.Cube
