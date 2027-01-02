module
public import Erdos1189.MaximumCount
public import Erdos1189.IntegerPolynomial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

theorem maximumSets_exact (k : ℕ) (hk : 5≤k) (S : Finset ℕ) :
    S∈maximumSets k ↔ Irreducible S ∧ S.card=k ∧ modulusMaximum S=enumeratedM k := by
  rw [maximumSets_spec k hk S,enumeratedM_exact k hk]
  constructor
  · rintro ⟨hI,hc,hTop⟩
    have hN := coverable_nonempty hI.1
    have hBound := irreducible_modulus_bound S hI _ (modulusMaximum_mem S hN)
    rw [hc] at hBound
    have hlo : 3*2^(k-3)≤modulusMaximum S := by
      rw [modulusMaximum,dite_eq_left hN]
      exact Finset.le_max' _ _ hTop
    exact ⟨hI,hc,Nat.le_antisymm hBound hlo⟩
  · rintro ⟨hI,hc,he⟩
    exact ⟨hI,hc,he ▸ modulusMaximum_mem S (coverable_nonempty hI.1)⟩

/-- The full maximum theorem and its exact enumeration of equality cases.
Subtraction is integer subtraction, as in the manuscript. -/
theorem maximum_theorem (k : ℕ) (hk : 5≤k) :
    (∀ S : Finset ℕ, Coverable S → 5≤S.card) ∧
    enumeratedM k=3*2^(k-3) ∧
    ((maximumSets k).card : ℤ)=2^(k-3)-(k:ℤ)+2 ∧
    (∀ S : Finset ℕ,S∈maximumSets k ↔ Irreducible S ∧ S.card=k ∧ modulusMaximum S=enumeratedM k) := by
  refine ⟨no_small_covering_set,enumeratedM_exact k hk,?_,maximumSets_exact k hk⟩
  rw [maximumSets_card k hk]
  have hPow (a : ℕ) (ha : 2≤a) : a+2≤2^a := by
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      rw [pow_succ]
      omega
  have hb := hPow (k-3) (by omega)
  have hle : k-2≤2^(k-3) := by omega
  rw [Int.natCast_sub hle,Int.natCast_pow,Int.natCast_sub (show 2≤k by omega)]
  change (2:ℤ)^(k-3)-((k:ℤ)-2) = (2:ℤ)^(k-3)-(k:ℤ)+2
  omega

end Erdos1189
