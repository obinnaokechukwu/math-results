module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases.WeightedMarked

abbrev Sample (N b : ℕ) := Fin b → Fin N

noncomputable def average {Ω : Type*} [Fintype Ω] (f : Ω→ℝ) : ℝ :=
  (∑ ω,f ω)/(Fintype.card Ω:ℝ)

noncomputable def indicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

def witnessSets (b k : ℕ) : Finset (Finset (Fin b)) :=
  Finset.univ.powersetCard k

noncomputable def markedOccurrence {N b : ℕ} (I Ic : Finset (Fin N)) (Y : Sample N b)
    (D : Finset (Fin b)) (i : Fin b) : ℝ :=
  indicator (Y i∈Ic ∧ ∀ j∈D.erase i,Y j∈I)

noncomputable def Zrow {N b : ℕ} (k : ℕ) (I Ic : Finset (Fin N))
    (Y : Sample N b) : ℝ :=
  ∑ D∈witnessSets b k,∑ i∈D,markedOccurrence I Ic Y D i

noncomputable def Zmark {N b : ℕ} {Row : Type*} [Fintype Row] (k : ℕ)
    (I Ic : Row→Finset (Fin N)) (Y : Sample N b) : ℝ :=
  ∑ x,Zrow k (I x) (Ic x) Y

end SharpSparseBases.WeightedMarked

