module

public import Init

@[expose] public section

namespace TwoTapes.AdaptiveCube

/-- The ordinary uniform cube: each n-bit list appears once. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def satisfies : List (Option Bool) → List Bool → Bool
  | [], [] => true
  | none :: m, _b :: w => satisfies m w
  | some a :: m, b :: w => (a == b) && satisfies m w
  | _, _ => false

def freeSlots : List (Option Bool) → Nat
  | [] => 0
  | none :: m => freeSlots m + 1
  | some _ :: m => freeSlots m

theorem words_of_cons_filter (n : Nat) (a : Option Bool) (m : List (Option Bool)) :
    ((words (n+1)).filter (satisfies (a::m))).length =
      match a with
      | none => ((words n).filter (satisfies m)).length * 2
      | some _ => ((words n).filter (satisfies m)).length := by
  cases a with
  | none =>
      simp [words, satisfies, List.filter_map, Function.comp_def, Nat.mul_two]
  | some a =>
      cases a <;> simp [words, satisfies, List.filter_map, Function.comp_def]

theorem satisfies_count (m : List (Option Bool)) :
    ((words m.length).filter (satisfies m)).length = 2^(freeSlots m) := by
  induction m with
  | nil => rfl
  | cons a m ih =>
      rw [List.length_cons, words_of_cons_filter, ih]
      cases a <;> simp [freeSlots, Nat.pow_succ]

/-- Read an out-of-range coordinate as unconstrained; writes are never made there
under the finite-box hypotheses. -/
def maskAt : List (Option Bool) → Nat → Option Bool
  | [], _ => none
  | a::_, 0 => a
  | _::m, i+1 => maskAt m i

def mark : List (Option Bool) → Nat → Bool → List (Option Bool)
  | [], _, _ => []
  | _::m, 0, b => some b :: m
  | a::m, i+1, b => a :: mark m i b

theorem length_mark (m : List (Option Bool)) (i : Nat) (b : Bool) :
    (mark m i b).length = m.length := by
  induction m generalizing i with
  | nil => rfl
  | cons a m ih => cases i <;> simp [mark, ih]

theorem maskAt_mark_same (m : List (Option Bool)) (i : Nat) (b : Bool)
    (hi : i < m.length) : maskAt (mark m i b) i = some b := by
  induction m generalizing i with
  | nil => simp at hi
  | cons a m ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [mark, maskAt]
          exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem maskAt_mark_diff (m : List (Option Bool)) (i j : Nat) (b : Bool)
    (different : i ≠ j) : maskAt (mark m i b) j = maskAt m j := by
  induction m generalizing i j with
  | nil => rfl
  | cons a m ih =>
      cases i with
      | zero => cases j with
        | zero => exact False.elim (different rfl)
        | succ j => rfl
      | succ i => cases j with
        | zero => rfl
        | succ j =>
          exact ih i j (fun h => different (congrArg Nat.succ h))

theorem freeSlots_mark (m : List (Option Bool)) (i : Nat) (b : Bool)
    (hi : i < m.length) (unused : maskAt m i = none) :
    freeSlots (mark m i b) + 1 = freeSlots m := by
  induction m generalizing i with
  | nil => simp at hi
  | cons a m ih =>
      cases i with
      | zero =>
          change a = none at unused
          subst a
          rfl
      | succ i =>
          have h := ih i (Nat.lt_of_succ_lt_succ hi) unused
          cases a <;> simp [mark, freeSlots] at * <;> omega

def emptyMask : Nat → List (Option Bool)
  | 0 => []
  | n+1 => none :: emptyMask n

theorem length_emptyMask (n : Nat) : (emptyMask n).length = n := by
  induction n <;> simp [emptyMask, *]

theorem maskAt_emptyMask (n i : Nat) : maskAt (emptyMask n) i = none := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i <;> simp [emptyMask, maskAt, ih]

theorem freeSlots_emptyMask (n : Nat) : freeSlots (emptyMask n) = n := by
  induction n <;> simp [emptyMask, freeSlots, *]

def install (n : Nat) : List (Nat × Bool) → List (Option Bool)
  | [] => emptyMask n
  | (i,b)::tail => mark (install n tail) i b

theorem length_install (n : Nat) (xs : List (Nat × Bool)) :
    (install n xs).length = n := by
  induction xs with
  | nil => exact length_emptyMask n
  | cons a xs ih =>
      cases a
      exact (length_mark _ _ _).trans ih

theorem maskAt_install_unlisted (n : Nat) (xs : List (Nat × Bool)) (j : Nat)
    (unlisted : ∀ a ∈ xs, a.1 ≠ j) : maskAt (install n xs) j = none := by
  induction xs with
  | nil => exact maskAt_emptyMask n j
  | cons a xs ih =>
      cases a with
      | mk i b =>
        rw [install, maskAt_mark_diff _ _ _ _ (unlisted _ (List.mem_cons_self ..))]
        exact ih (fun a ha => unlisted a (List.mem_cons_of_mem _ ha))

theorem freeSlots_install (n : Nat) (xs : List (Nat × Bool))
    (inside : ∀ a ∈ xs, a.1 < n) (unique : xs.Pairwise (fun a b => a.1 ≠ b.1)) :
    freeSlots (install n xs) + xs.length = n := by
  induction xs with
  | nil => simpa [install] using freeSlots_emptyMask n
  | cons a xs ih =>
      rcases a with ⟨i,b⟩
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp unique
      have hin : i < (install n xs).length := by
        rw [length_install]
        exact inside _ (List.mem_cons_self ..)
      have hu := maskAt_install_unlisted n xs i
        (fun a ha he => hhead a ha he.symm)
      have hstep := freeSlots_mark (install n xs) i b hin hu
      have hrest := ih (fun a ha => inside a (List.mem_cons_of_mem _ ha)) htail
      simp only [install, List.length_cons]
      omega

theorem installed_exact_count (n : Nat) (xs : List (Nat × Bool))
    (inside : ∀ a ∈ xs, a.1 < n) (unique : xs.Pairwise (fun a b => a.1 ≠ b.1)) :
    ((words n).filter (satisfies (install n xs))).length = 2^(n-xs.length) := by
  have h := satisfies_count (install n xs)
  rw [length_install] at h
  rw [h]
  congr 1
  have hu := freeSlots_install n xs inside unique
  omega

end TwoTapes.AdaptiveCube
