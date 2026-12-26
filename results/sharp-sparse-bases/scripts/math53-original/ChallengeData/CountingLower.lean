module
public import ChallengeData.Tables
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

universe u v

variable {h : ℕ}

def mSubsets (A : Type u) [Fintype A] (m : ℕ) : Finset (Finset A) :=
  Finset.univ.powersetCard m

noncomputable def uniformProbability (A : Type u) [Fintype A] (m : ℕ)
    (E : Finset A → Prop) : ℝ := by
  classical
  exact (@Finset.filter (Finset A) E (fun _ ↦ Classical.propDecidable _) (mSubsets A m)).card / ((mSubsets A m).card:ℝ)

noncomputable def smallLists (A : Type u) [Fintype A] (q : ℕ) : Finset (Finset A) := by
  classical
  exact Finset.univ.powerset.filter (fun B ↦ B.card≤q)

theorem weighted_box_probability_bound {α : Fin h→Type u} [∀ i,Fintype (α i)]
    {A : Type u} [Fintype A] [DecidableEq A] [Nonempty A]
    (T : Tuple α→A) (N : ℕ) (hA : Fintype.card A=N)
    (hα : ∀ i,Fintype.card (α i)=N) (w : Fin h→ℝ) (hw : ∀ i,1≤w i)
    (m q : ℕ) (hm : m≤N) (hq : q≤h*N) :
    uniformProbability A m (fun S ↦ ∃ B : Box α, weightedCost w B≤q ∧ Covers T B S) ≤
      (q+1:ℝ)*(Real.exp 1*(h:ℝ)*N/q)^q*((q:ℝ)^h/(N*(∏ i,w i)))^m := by
  sorry

theorem common_list_probability_bound {A : Type u} [Fintype A] [DecidableEq A] [Nonempty A]
    (T : (Fin h→A)→A) (hh : 1≤h) (N : ℕ) (hA : Fintype.card A=N)
    (m q : ℕ) (hm : m≤N) (hq : q≤N) :
    uniformProbability A m (fun S ↦ ∃ B : Finset A,B.card≤q ∧ Covers T (commonBox B) S) ≤
      (q+1:ℝ)*(Real.exp 1*(h:ℝ)*N/q)^q*((q:ℝ)^h/N)^m := by
  sorry

end SharpSparseBases

