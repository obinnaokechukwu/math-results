module
public import Erdos1189.ActualReciprocalMatching

@[expose] public section
namespace Erdos1189

/-- Addition of a common omitted reciprocal, with the desired order. -/
theorem reciprocal_add_omitted (a b c : ℚ) (h : a≤b) : a+c≤c+b := by
  rw [add_comm a c]
  exact add_le_add le_rfl h

/-- At equality exactly the designated row is unmatched. -/
theorem actual_tight_reciprocal_bill (S : Finset ℕ) (hS : Irreducible S) (r : ℕ) (hr:r∈S)
    (he : primePowerCost (commonPeriod S)=S.card-1) :
    reciprocalWeight S≤(r:ℚ)⁻¹+digitHarmonicSum (commonPeriod S) := by
  rw [←reciprocalWeight_erase_add S r hr]
  exact reciprocal_add_omitted (reciprocalWeight (S.erase r))
    (digitHarmonicSum (commonPeriod S)) ((r:ℚ)⁻¹) (actual_tight_erase_bill S hS r hr he)

end Erdos1189
