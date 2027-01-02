module
public import Erdos1189.DivisorRelaxationFinite
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Every divisor through k already belongs to the actual k smallest
nontrivial divisors, provided there are k of them. -/
theorem mem_firstDivisors_of_le {N k n : ℕ} (hk:k≤(nontrivialDivisors N).card)
    (hn:n∈nontrivialDivisors N) (hnk:n≤k) : n∈firstDivisors N k := by
  rw [firstDivisors,dite_eq_left hk]
  by_contra hnot
  have hsub : firstElements (nontrivialDivisors N) k hk⊆Finset.Icc 1 (n-1) := by
    intro x hx
    have hxD:=firstElements_subset (nontrivialDivisors N) k hk hx
    have hxPos := (mem_nontrivialDivisors.mp hxD).1
    have hlt := firstElements_before (nontrivialDivisors N) k hk hx hn hnot
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hc := Finset.card_le_card hsub
  rw [firstElements_card,Nat.card_Icc] at hc
  have hn2 : 2≤n := (mem_nontrivialDivisors.mp hn).1
  omega

end Erdos1189
