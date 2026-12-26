module
public import ChallengeData.WeightedGridSelection
public import ChallengeData.WeightedPivot
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

universe u

variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype Y] [DecidableEq Y] [DecidableEq X] [Fintype C]
  [∀ i,DecidableEq (Z i)] {b : Fin d→ℕ}

noncomputable def gridMisalignedColumns {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) : Finset Y :=
  Finset.univ.biUnion (fun i : Fin d=>gridBadColumns G x x' i)

def gridCommonTupleColumns {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) (k : GridIndex b) : Finset Y :=
  Finset.univ.filter (fun y=>(k,y)∈G.sites x ∧ (k,y)∈G.sites x')

section Trimmed

variable [Fintype X] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]

end Trimmed

end SharpSparseBases

