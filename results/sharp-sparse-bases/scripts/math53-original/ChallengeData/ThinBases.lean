module
public import ChallengeData.PrimeBases
public import ChallengeData.CountingLower
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

open Filter Real

namespace SharpSparseBases

noncomputable def countUpTo (S : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter fun x ↦ x∈S).card

noncomputable def rootScale (h n : ℕ) : ℝ := (n:ℝ)^((h:ℝ)⁻¹)

def CountLittleO (S : Set ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, (countUpTo S n:ℝ) ≤ ε*g n

def EnvelopeLittleO (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, f n ≤ ε*g n

end SharpSparseBases

