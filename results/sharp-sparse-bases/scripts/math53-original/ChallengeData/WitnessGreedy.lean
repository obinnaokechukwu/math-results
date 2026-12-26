module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

public section

namespace SharpSparseBases

open scoped BigOperators

universe u v w z

noncomputable def uniformMean {Ω : Type u} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω

def coveredRows {X : Type u} {A : Type v} [DecidableEq A] (cover : X → Finset A)
    (rows : Finset X) : Finset A := rows.biUnion cover

noncomputable def markedWitnessCount {W : Type u} {A : Type v} [DecidableEq A]
    (success : Finset W) (target : W → Finset A) (a : A) : ℝ :=
  ((success.filter fun w => a ∈ target w).card : ℝ)

theorem greedy_selection {Ω : Type u} {X : Type v} {A : Type w} {W : Type z}
    [Fintype Ω] [Nonempty Ω] [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (cover : Ω → X → Finset A) (row : W → X) (target : W → Finset A)
    (success : Ω → Finset W) (k : ℕ) (hk : 0 < k) (δ C μ : ℝ)
    (hδ : 0 < δ) (hδ' : δ < 1) (hC : 0 < C) (hμ : 0 < μ)
    (hr : 0 < Fintype.card A)
    (hcard : ∀ ω w, w ∈ success ω → (target w).card = k)
    (hsub : ∀ ω w, w ∈ success ω → target w ⊆ cover ω (row w))
    (hmean : ∀ a, uniformMean (fun ω => markedWitnessCount (success ω) target a) = μ)
    (hmoment : ∀ a, uniformMean (fun ω => (markedWitnessCount (success ω) target a)^2) ≤ C*μ^2) :
    ∃ (ω : Ω) (rows : Finset X),
      δ^2 * Fintype.card A / C ≤ ((coveredRows (cover ω) rows).card : ℝ) ∧
      (rows.card : ℝ) * ((1-δ)*k) ≤ (coveredRows (cover ω) rows).card := by
  sorry

end SharpSparseBases

