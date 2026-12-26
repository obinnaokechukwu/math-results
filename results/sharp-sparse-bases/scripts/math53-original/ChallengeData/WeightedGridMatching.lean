module
public import ChallengeData.WeightedGridMoments
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

universe u

section General

variable {A : Type u} [Fintype A] [DecidableEq A]

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

end General

section Grid

variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype Y] [DecidableEq Y] [DecidableEq X] [Fintype C]
  [∀ i,DecidableEq (Z i)] {b : Fin d→ℕ}

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def retainedCross {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) (i : Fin d) : Finset (CrossIndex b Y) :=
  Finset.univ.filter (fun p=>(p.1,p.2.2)∈G.sites x ∧
    (p.2.1,p.2.2)∈G.sites x' ∧ p.1 i≠p.2.1 i)

noncomputable def gridBadColumns {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) (i : Fin d) : Finset Y :=
  (retainedCross G x x' i).image (fun p=>p.2.2)

end Grid

end SharpSparseBases

