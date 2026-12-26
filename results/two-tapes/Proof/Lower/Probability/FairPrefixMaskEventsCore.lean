module

public import FairPrefixMasks

@[expose] public section

namespace FairPrefixMasks

/-- The exact stream predicate of the existing finite mask. -/
def maskEventPred {n : Nat} (m : Mask n) : (Nat → Bool) → Prop :=
  fun x => eval m x 0 = true

def maskPrefixWord (n : Nat) (x : Nat → Bool) : Fin n → Bool := fun i => x i.val

/-- Canonical completion is used only to choose a finite word rep. -/
def maskWordZeroComplete {n : Nat} (w : Fin n → Bool) (j : Nat) : Bool :=
  if h : j < n then w ⟨j, h⟩ else false

theorem maskWordZeroComplete_on {n : Nat} (w : Fin n → Bool) (j : Nat) (hj : j < n) :
    maskWordZeroComplete w j = w ⟨j, hj⟩ := by
  simp [maskWordZeroComplete, hj]

theorem maskEventPred_prefix {n : Nat} (s x : Nat → Bool) :
    maskEventPred (prefixMask s n 0) x ↔ ∀ j, j < n → x j = s j := by
  simpa only [maskEventPred, Nat.zero_add] using eval_prefixMask s x n 0

/-- Exact finite prefix decomposition over the genuine mask, without a
measurable-space or probability premise. -/
theorem maskEventPred_finite_union {n : Nat} (m : Mask n) (x : Nat → Bool) :
    maskEventPred m x ↔
      ∃ w : Fin n → Bool, (∀ j : Fin n, x j.val = w j) ∧
        maskEventPred m (maskWordZeroComplete w) := by
  constructor
  · intro hx
    let w := maskPrefixWord n x
    have eq : eval m x 0 = eval m (maskWordZeroComplete w) 0 := by
      apply eval_congr
      intro j hj
      rw [Nat.zero_add]
      exact (maskWordZeroComplete_on w j hj).symm
    exact ⟨w, fun _ => rfl, eq.symm.trans hx⟩
  · rintro ⟨w, hw, hit⟩
    have eq : eval m x 0 = eval m (maskWordZeroComplete w) 0 := by
      apply eval_congr
      intro j hj
      rw [Nat.zero_add]
      exact (hw ⟨j, hj⟩).trans (maskWordZeroComplete_on w j hj).symm
    exact eq.trans hit

theorem count_empty_prefix (n : Nat) : count (fill false n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fill, count, ih]

theorem count_single_prefix (s : Nat → Bool) (n i : Nat) :
    count (prefixMask s n i) = 1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
      cases h : s i <;> simp [prefixMask, h, count, count_empty_prefix, ih]

end FairPrefixMasks
