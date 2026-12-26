module
public import ChallengeData.WeightedSourcePivot
public import ChallengeData.WeightedGridThinning
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

universe u

variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}

structure GridBox (X Y : Type u) (Z : Fin d→Type u) where
  rows : Finset X
  middle : ∀ i,Finset (Z i)
  last : Finset Y

def GridBox.meets (B : GridBox X Y Z) (p : GridCell X Y Z) : Prop :=
  p.1∈B.rows ∧ (∀ i,p.2.1 i∈B.middle i) ∧ p.2.2∈B.last

noncomputable def GridBox.cost (W : Fin (d+1)→ℝ) (B : GridBox X Y Z) : ℝ :=
  B.rows.card+(∑ i : Fin d,W i.castSucc*(B.middle i).card)+W (Fin.last d)*B.last.card

variable [DecidableEq X] [DecidableEq Y] [∀ i,DecidableEq (Z i)]

def GridBox.covers (B : GridBox X Y Z) (E : C→Finset (GridCell X Y Z)) (S : Finset C) : Prop :=
  ∀ c∈S,∃ p∈E c,B.meets p

variable [DecidableEq C]

end SharpSparseBases

