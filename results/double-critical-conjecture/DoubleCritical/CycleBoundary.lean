module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Boundary edges of a cyclic support (manuscript §5.1)
The adjacent-sum forms detect edges crossing the support of the difference
word. A nonempty proper cyclic support necessarily has an entering and a
leaving edge, not merely one transition. -/

@[expose] public section

open scoped BigOperators

namespace DoubleCritical.CycleBoundary

def Enter {d : ℕ} (b : Fin d → Bool) (i : Fin d) : Prop :=
  b i = false ∧ b (finRotate d i) = true

def Leave {d : ℕ} (b : Fin d → Bool) (i : Fin d) : Prop :=
  b i = true ∧ b (finRotate d i) = false

instance {d : ℕ} (b : Fin d → Bool) (i : Fin d) : Decidable (Enter b i) :=
  inferInstanceAs (Decidable (b i = false ∧ b (finRotate d i) = true))
instance {d : ℕ} (b : Fin d → Bool) (i : Fin d) : Decidable (Leave b i) :=
  inferInstanceAs (Decidable (b i = true ∧ b (finRotate d i) = false))

/-- A Boolean word invariant under one step of the cycle is constant. -/
theorem constant_of_shift {d : ℕ} [NeZero d] (b : Fin d → Bool)
    (h : ∀ i, b (finRotate d i) = b i) : ∀ i, b i = b 0 := by
  intro i
  have he : ∀ k : ℕ, b ((finRotate d)^[k] 0) = b 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', h, ih]
  have hi : (finRotate d)^[i.val] 0 = i := by
    rw [← finCycle_eq_finRotate_iterate (k := i)]
    simp [finCycle]
  simpa [hi] using he i.val

/-- A transition exists in any word with both values. -/
theorem exists_enter_or_leave {d : ℕ} [NeZero d] (b : Fin d → Bool)
    (h0 : ∃ i, b i = false) (h1 : ∃ i, b i = true) :
    ∃ i, Enter b i ∨ Leave b i := by
  by_contra hn
  have h : ∀ i, b (finRotate d i) = b i := by
    intro i
    by_cases he : b i = false
    · have hb : b (finRotate d i) = false := by
        cases hi : b (finRotate d i)
        · rfl
        · exact (hn ⟨i, Or.inl ⟨he, hi⟩⟩).elim
      exact hb.trans he.symm
    · have ht : b i = true := by cases hi : b i <;> simp_all
      have hb : b (finRotate d i) = true := by
        cases hi : b (finRotate d i)
        · exact (hn ⟨i, Or.inr ⟨ht, hi⟩⟩).elim
        · rfl
      exact hb.trans ht.symm
  obtain ⟨i, hi⟩ := h0
  obtain ⟨j, hj⟩ := h1
  have he := (constant_of_shift b h i).trans (constant_of_shift b h j).symm
  rw [hi,hj] at he
  contradiction

/-- Telescoping the indicator differences around the permutation gives
exact equality of entering and leaving boundary counts. -/
theorem enter_card_eq_leave_card {d : ℕ} (b : Fin d → Bool) :
    (Finset.univ.filter (Enter b)).card = (Finset.univ.filter (Leave b)).card := by
  classical
  let f : Fin d → ℤ := fun i => if b i = true then 1 else 0
  have hd (i : Fin d) : f (finRotate d i) - f i =
      (if Enter b i then 1 else 0) - (if Leave b i then 1 else 0) := by
    cases h1 : b i <;> cases h2 : b (finRotate d i) <;>
      simp only [f, Enter, Leave, h1, h2] <;> decide
  have hs := congrArg (fun g : Fin d → ℤ => ∑ i, g i) (funext hd)
  simp only [Finset.sum_sub_distrib] at hs
  have hp : (∑ i, f (finRotate d i)) = ∑ i, f i := Equiv.sum_comp (finRotate d) f
  rw [hp, sub_self, Finset.sum_boole, Finset.sum_boole] at hs
  exact_mod_cast (sub_eq_zero.mp hs.symm)

/-- Distinct entering and leaving indices furnish the two boundary
adjacent-sum forms used by the low-support separation proof. -/
theorem exists_two_boundary_edges {d : ℕ} [NeZero d] (b : Fin d → Bool)
    (h0 : ∃ i, b i = false) (h1 : ∃ i, b i = true) :
    ∃ i j, i ≠ j ∧ Enter b i ∧ Leave b j := by
  classical
  obtain ⟨i, hi | hi⟩ := exists_enter_or_leave b h0 h1
  · have hu : (Finset.univ.filter (Enter b)).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hv : (Finset.univ.filter (Leave b)).Nonempty := by
      rw [← Finset.card_pos, ← enter_card_eq_leave_card b]
      exact Finset.card_pos.mpr hu
    obtain ⟨j, hj⟩ := hv
    have hj' := (Finset.mem_filter.mp hj).2
    refine ⟨i,j,?_,hi,hj'⟩
    rintro rfl
    exact Bool.false_ne_true (hi.1.symm.trans hj'.1)
  · have hv : (Finset.univ.filter (Leave b)).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hu : (Finset.univ.filter (Enter b)).Nonempty := by
      rw [← Finset.card_pos, enter_card_eq_leave_card b]
      exact Finset.card_pos.mpr hv
    obtain ⟨j, hj⟩ := hu
    have hj' := (Finset.mem_filter.mp hj).2
    refine ⟨j,i,?_,hj',hi⟩
    rintro rfl
    exact Bool.false_ne_true (hj'.1.symm.trans hi.1)

end DoubleCritical.CycleBoundary
