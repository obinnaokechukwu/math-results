module
public import ChallengeData.Tables
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

def NatBasisCovers (h : ℕ) (A B : Set ℕ) : Prop :=
  ∀ a∈A, ∃ t : Fin h → ℕ, (∀ i,t i∈B) ∧ ∑ i,t i=a

def IntBasisCovers (h : ℕ) (A B : Set ℤ) : Prop :=
  ∀ a∈A, ∃ t : Fin h → ℤ, (∀ i,t i∈B) ∧ ∑ i,t i=a

def PrimeShiftCovers (d : ℕ) (A P D : Set ℕ) : Prop :=
  ∀ a∈A, ∃ t : Fin d → ℕ, (∀ i,t i∈P) ∧ ∃ y∈D, (∑ i,t i)+y=a

end SharpSparseBases

