module
public import Erdos1189.RelaxedNonempty
public import Erdos1189.IntegerSimpson
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- The exact first assertion of Proposition 10.1 on every genuine irreducible
k-set, before taking its maximum. No premise about the classification. -/
theorem reciprocalWeight_le_relaxed (S : Finset ℕ) (hS : Irreducible S) :
    reciprocalWeight S≤relaxedDivisorValue S.card := by
  have hcost := irreducible_primePowerCost S hS
  exact reciprocal_le_relaxed_from_simpson hS.1.1 (by omega)

end Erdos1189
