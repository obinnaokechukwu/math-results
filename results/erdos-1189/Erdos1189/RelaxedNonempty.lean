module
public import Erdos1189.DivisorRelaxationFinite
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- The relaxed finite extremum is nonempty at every k≥5, independently of
classification or the sharp maximum modulus theorem. -/
theorem relaxedPeriods_nonempty {k : ℕ} (hk:5≤k) : (relaxedPeriods k).Nonempty := by
  let e := k-3
  let N := 2^e*3
  have hN : N≠0 := mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)
  have hF : primePowerCost N=k-1 := by
    dsimp only [N]
    rw [primePowerCost_mul (pow_ne_zero _ (by decide)) (by decide),primePowerCost_pow_two,
      primePowerCost_prime Nat.prime_three]
    dsimp [e]
    omega
  have hCard : N.divisors.card=(e+1)*2 := by
    have hc := Nat.Coprime.pow_left e (by decide : Nat.Coprime 2 3)
    change (2^e*3).divisors.card=(e+1)*2
    rw [hc.card_divisors_mul,Nat.divisors_prime_pow Nat.prime_two,Nat.prime_three.divisors]
    simp
  have hOne : 1∈N.divisors := Nat.one_mem_divisors.mpr hN
  have hMany : k≤(nontrivialDivisors N).card := by
    rw [nontrivialDivisors_eq_erase,Finset.card_erase_of_mem hOne,hCard]
    dsimp [e]
    omega
  exact ⟨N,mem_relaxedPeriods.mpr ⟨hN,hF,hMany⟩⟩

end Erdos1189
