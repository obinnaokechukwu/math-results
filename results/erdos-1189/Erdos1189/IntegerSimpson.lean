module
public import Erdos1189.PrimeDigitCost
public import Erdos1189.Simpson

@[expose] public section
namespace Erdos1189

/-- Simpson's inequality for actual distinct integer moduli, with
irreducibility against all possible reassignment of a proper subset. -/
theorem irreducible_primePowerCost (S : Finset ℕ) (hI : Irreducible S) :
    1 + primePowerCost (commonPeriod S) ≤ S.card := by
  have hS : ValidModuli S := hI.1.1
  have h := irreducible_digit_cost (digitAlphabet (commonPeriod S))
    (digitAlphabet_ge_two (commonPeriod S))
    (modulusSupport (commonPeriod S)) S ((irreducible_iff_primeDigit S hS).mp hI)
  rw [used_digitCost_commonPeriod S hS] at h
  exact h

end Erdos1189
