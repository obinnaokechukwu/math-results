module
public import Erdos1189.SmallBinSampling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- The last-bin symbol is independent of the original small sample;
a fixed assigned last symbol contributes exactly its genuine uniform
alphabet mass. -/
theorem independent_last_digit {Z D:Type*} [Fintype Z] [Fintype D]
    (m:Z → ℝ) (d:D → ℝ) (P:Z → Prop) (a:D) :
    (∑ z:Z×D,if P z.1 ∧ z.2=a then m z.1*d z.2 else 0)=
      (∑ z:Z,if P z then m z else 0)*d a := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz:P z
  · simp only [hz,true_and,ite_true]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hn
      exact False.elim (hn (Finset.mem_univ _))
  · simp [hz]

/-- A fixed symbol at the last prime has mass at most 1/a_i, on its
actual surviving alphabet, including zero outside that alphabet. -/
theorem uniformDigitMass_le {D:Type*} [DecidableEq D] (A:Finset D)
    (a:D) : uniformDigitMass A a≤1/(A.card:ℝ) := by
  unfold uniformDigitMass
  split
  · exact le_rfl
  · positivity

end Erdos1189
