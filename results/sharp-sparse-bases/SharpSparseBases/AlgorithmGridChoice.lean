module
public import SharpSparseBases.AlgorithmGridConditional
public import SharpSparseBases.AlgorithmGridEvaluate
import all SharpSparseBases.WeightedGridSelection
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
universe u
variable {d : ℕ} {b : Fin d→ℕ} {Z : Fin d→Type u} {X Y : Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]

def valuesGrid (g : ∀ s : GridSlot b,Z s.1) : GridDraw Z b :=
  fun i j=>g ⟨i,j⟩

def gridChoose (order : ∀ s : GridSlot b,List (Z s.1)) (slots : List (GridSlot b)) (F : Finset (GridCell X Y Z)) (S : GridSupports Z b)
    (base : SupportAssignment S) (a : ℕ) (B RT : ℚ) : GridDraw Z b :=
  supportGrid (chooseAll order (fun S base=>gridEvaluate F S base a B RT)
    S base slots)

omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem gridChoose_correct (order : ∀ s : GridSlot b,List (Z s.1)) (slots : List (GridSlot b))
    (horder : ∀ s a,a∈order s) (hslots : ∀ s,s∈slots) (F : Finset (GridCell X Y Z)) (S : GridSupports Z b)
    (base : SupportAssignment S) (a : ℕ) (B RT : ℚ) :
    uniformMean (fun g : SupportAssignment S=>gridScore F (supportGrid g) a B RT)≤
      gridScore F (gridChoose order slots F S base a B RT) a B RT := by
  unfold gridChoose
  exact chooseAll_correct order horder (fun S base=>gridEvaluate F S base a B RT)
    (fun g=>gridScore F (valuesGrid g) a B RT)
    (fun S base=>gridEvaluate_exact F S base a B RT)
    S base slots (by intro i hi;exact (hi (hslots i)).elim)

def fullGridSupport : GridSupports Z b := fun _=>Finset.univ

def fullGridSeed (g : GridDraw Z b) : SupportAssignment (fullGridSupport (Z:=Z) (b:=b)) :=
  fun s=>⟨g s.1 s.2,Finset.mem_univ _⟩

def fullGridEquiv :
    GridDraw Z b ≃ SupportAssignment (fullGridSupport (Z:=Z) (b:=b)) where
  toFun := fullGridSeed
  invFun := supportGrid
  left_inv _:=rfl
  right_inv p:=by funext s;apply Subtype.ext;rfl

omit [∀ i,Nonempty (Z i)] in
theorem gridChoose_full (order : ∀ s : GridSlot b,List (Z s.1)) (slots : List (GridSlot b))
    (horder : ∀ s a,a∈order s) (hslots : ∀ s,s∈slots) (F : Finset (GridCell X Y Z)) (seed : GridDraw Z b)
    (a : ℕ) (B RT : ℚ) :
    uniformMean (fun g : GridDraw Z b=>gridScore F g a B RT)≤
      gridScore F (gridChoose order slots F fullGridSupport (fullGridSeed seed) a B RT) a B RT := by
  rw [uniformMean_equiv fullGridEquiv]
  exact gridChoose_correct order slots horder hslots F _ _ a B RT

end SharpSparseBases.Algorithm
