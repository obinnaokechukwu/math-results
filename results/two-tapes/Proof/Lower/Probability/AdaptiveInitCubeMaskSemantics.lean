module

public import AdaptiveInitCubeMaskCount

@[expose] public section

namespace TwoTapes.AdaptiveCube

def readAt : List Bool → Nat → Bool
  | [], _ => false
  | b::_, 0 => b
  | _::w, i+1 => readAt w i

theorem length_mem_words (n : Nat) (w : List Bool) (mem : w ∈ words n) : w.length = n := by
  induction n generalizing w with
  | zero =>
      simp only [words, List.mem_singleton] at mem
      subst w
      rfl
  | succ n ih =>
      simp only [words, List.mem_append, List.mem_map] at mem
      rcases mem with h | h <;> obtain ⟨v,hv,rfl⟩ := h <;>
        simp [ih v hv]

/-- Pointwise mask semantics for a genuine listed word of matching length. -/
theorem satisfies_iff_coords (m : List (Option Bool)) (w : List Bool)
    (equal : w.length = m.length) :
    satisfies m w = true ↔ ∀ j b, maskAt m j = some b → readAt w j = b := by
  induction m generalizing w with
  | nil =>
      cases w with
      | nil => simp [satisfies, maskAt]
      | cons x xs => simp at equal
  | cons a m ih =>
      cases w with
      | nil => simp at equal
      | cons x w =>
        have el : w.length = m.length := Nat.succ.inj equal
        have ihw := ih w el
        cases a with
        | none =>
            change satisfies m w = true ↔ _
            rw [ihw]
            constructor
            · intro h j b hj
              cases j with
              | zero => simp [maskAt] at hj
              | succ j => exact h j b hj
            · intro h j b hj
              exact h (j+1) b hj
        | some a =>
            constructor
            · intro h j b hj
              have hb : a = x ∧ satisfies m w = true := by
                simpa [satisfies, Bool.and_eq_true_iff] using h
              cases j with
              | zero =>
                  have he : a = b := Option.some.inj hj
                  exact hb.1.symm.trans he
              | succ j => exact (ihw.mp hb.2) j b hj
            · intro h
              have hb : x = a := h 0 a rfl
              have ht : satisfies m w = true := ihw.mpr (fun j b hj => h (j+1) b hj)
              simp [satisfies, hb, ht]

theorem install_lookup_iff (n : Nat) (xs : List (Nat × Bool))
    (inside : ∀ a ∈ xs, a.1 < n) (unique : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (j : Nat) (b : Bool) :
    maskAt (install n xs) j = some b ↔ (j,b) ∈ xs := by
  induction xs with
  | nil => simp [install, maskAt_emptyMask]
  | cons a xs ih =>
      rcases a with ⟨i,c⟩
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp unique
      have hin := inside (i,c) (List.mem_cons_self ..)
      have hin' : i < (install n xs).length := by rwa [length_install]
      have rest := ih (fun a ha => inside a (List.mem_cons_of_mem _ ha)) htail
      by_cases same : i = j
      · subst j
        have off : (i,b) ∉ xs := fun hm => hhead (i,b) hm rfl
        simp [install, maskAt_mark_same _ _ _ hin', off, eq_comm]
      · rw [install, maskAt_mark_diff _ _ _ _ same, rest]
        have headNe : (j,b) ≠ (i,c) := fun h => same (congrArg Prod.fst h).symm
        simp [headNe]

theorem satisfies_installed_iff (n : Nat) (xs : List (Nat × Bool))
    (inside : ∀ a ∈ xs, a.1 < n) (unique : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (w : List Bool) (word : w ∈ words n) :
    satisfies (install n xs) w = true ↔ ∀ a ∈ xs, readAt w a.1 = a.2 := by
  have lengthEq : w.length = (install n xs).length := by
    rw [length_install]
    exact length_mem_words n _ word
  rw [satisfies_iff_coords _ _ lengthEq]
  constructor
  · intro h a ha
    exact h a.1 a.2 ((install_lookup_iff n xs inside unique a.1 a.2).mpr ha)
  · intro h j b hab
    exact h (j,b) ((install_lookup_iff n xs inside unique j b).mp hab)

theorem exact_position_filter_count (n : Nat) (xs : List (Nat × Bool))
    (inside : ∀ a ∈ xs, a.1 < n) (unique : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (select : List Bool → Bool)
    (realizes : ∀ w ∈ words n, select w = true ↔ ∀ a ∈ xs, readAt w a.1 = a.2) :
    ((words n).filter select).length = 2^(n-xs.length) := by
  have eqFilter : (words n).filter select = (words n).filter (satisfies (install n xs)) := by
    apply List.filter_congr
    intro w hw
    have same := (realizes w hw).trans (satisfies_installed_iff n xs inside unique w hw).symm
    cases h₁ : select w <;> cases h₂ : satisfies (install n xs) w <;> simp_all
  rw [eqFilter]
  exact installed_exact_count n xs inside unique

end TwoTapes.AdaptiveCube
