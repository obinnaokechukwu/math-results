module
public import Erdos1189.LocalHall

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

/-- Simpson's total digit-cost inequality, also when no digit is used. -/
theorem irreducible_digit_cost (p : ι → ℕ) (hp : ∀ i,2≤p i)
    (support : ρ → Finset ι) (R : Finset ρ) (hI : RowIrreducible p support R) :
    1 + digitCost p (usedDigits support R) ≤ R.card := by
  classical
  let U := usedDigits support R
  by_cases hU : U.Nonempty
  · exact (local_hall p hp support R hI U hU Finset.Subset.rfl).trans
      (Finset.card_le_card (Finset.filter_subset _ _))
  · have hE : U=∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    change 1 + digitCost p U ≤ R.card
    rw [hE]
    have hR := Finset.card_pos.mpr (rowCoverable_nonempty hp hI.1)
    simpa [digitCost] using hR

end Erdos1189
