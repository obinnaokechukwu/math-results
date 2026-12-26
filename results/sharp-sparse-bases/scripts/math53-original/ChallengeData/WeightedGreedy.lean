module
public import ChallengeData.WeightedMarked
public import ChallengeData.WitnessGreedy
public import Mathlib.Data.Finset.Prod

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases.WeightedGreedy

open WeightedMarked

variable {Row C : Type*} [Fintype Row] [DecidableEq Row] [Fintype C] [DecidableEq C]

def markColumns {N : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset C) (c : C) :
    Finset (Fin N) := I.filter (fun y=>c∈marks y)

def rowCover {N b : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset C)
    (Y : Sample N b) : Finset C :=
  (Finset.univ.filter (fun i=>Y i∈I)).biUnion (fun i=>marks (Y i))

noncomputable def Z {N b : ℕ} (k : ℕ) (I : Row→Finset (Fin N))
    (marks : Row→Fin N→Finset C) (Y : Sample N b) (c : C) : ℝ :=
  Zmark k I (fun x=>markColumns (I x) (marks x) c) Y

end SharpSparseBases.WeightedGreedy

