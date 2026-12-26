module
public import SharpSparseBases.WeightedGridSelection
import all SharpSparseBases.WeightedGridSelection
import Mathlib.Tactic

/-! # Physical draw dependencies of the source intermediate score terms.
Each collision list atom depends only on distinct slots at its endpoints.
The term tests raw cells, not individual carried marks. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
universe u
variable {d : ℕ} {b : Fin d→ℕ} {Z : Fin d→Type u} {X Y : Type u}
abbrev GridSlot (b : Fin d→ℕ) := Σ i, Fin (b i)

def tupleSlots (p : GridIndex b) : Finset (GridSlot b) :=
  Finset.univ.image (fun i=>⟨i,p i⟩)

def crossSlots {a : ℕ} (p : Fin a→CrossIndex b Y) : Finset (GridSlot b) :=
  Finset.univ.biUnion fun t=>tupleSlots (p t).1 ∪ tupleSlots (p t).2.1

theorem tupleSlots_card (p : GridIndex b) : (tupleSlots p).card≤d := by
  unfold tupleSlots
  exact Finset.card_image_le.trans_eq (by simp)

theorem crossSlots_card {a : ℕ} (p : Fin a→CrossIndex b Y) :
    (crossSlots p).card≤2*a*d := by
  unfold crossSlots
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _t : Fin a,2*d := Finset.sum_le_sum fun t _=>
      (Finset.card_union_le _ _).trans (by
        have h₁:=tupleSlots_card (p t).1
        have h₂:=tupleSlots_card (p t).2.1
        omega)
    _ = _ := by simp; ring

def Agrees (S : Finset (GridSlot b)) (g h : GridDraw Z b) : Prop :=
  ∀ s∈S,g s.1 s.2=h s.1 s.2

theorem gridValue_agrees {g h : GridDraw Z b} {p : GridIndex b}
    (ha : Agrees (tupleSlots p) g h) : gridValue g p=gridValue h p := by
  funext i
  exact ha ⟨i,p i⟩ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem rawAtom_local (F : Finset (GridCell X Y Z)) (x : X) (y : Y) (p : GridIndex b)
    (g h : GridDraw Z b) (ha : Agrees (tupleSlots p) g h) :
    (x,gridValue g p,y)∈F ↔ (x,gridValue h p,y)∈F := by
  rw [gridValue_agrees ha]

theorem withinAtom_local (F : Finset (GridCell X Y Z)) (x : X)
    (p q : GridIndex b) (y : Y) (g h : GridDraw Z b)
    (ha : Agrees (tupleSlots p∪tupleSlots q) g h) :
    (p≠q ∧ (x,gridValue g p,y)∈F ∧ (x,gridValue g q,y)∈F) ↔
    (p≠q ∧ (x,gridValue h p,y)∈F ∧ (x,gridValue h q,y)∈F) := by
  rw [gridValue_agrees (fun s hs=>ha s (Finset.mem_union_left _ hs)),
      gridValue_agrees (fun s hs=>ha s (Finset.mem_union_right _ hs))]

theorem crossAtom_local {a : ℕ} (F : Finset (GridCell X Y Z)) (x x' : X) (i : Fin d)
    (p : Fin a→CrossIndex b Y) (g h : GridDraw Z b) (ha : Agrees (crossSlots p) g h) :
    (crossDisjoint i p ∧ ∀ t,(x,gridValue g (p t).1,(p t).2.2)∈F ∧
      (x',gridValue g (p t).2.1,(p t).2.2)∈F) ↔
    (crossDisjoint i p ∧ ∀ t,(x,gridValue h (p t).1,(p t).2.2)∈F ∧
      (x',gridValue h (p t).2.1,(p t).2.2)∈F) := by
  have h₁ (t : Fin a) : gridValue g (p t).1=gridValue h (p t).1 :=
    gridValue_agrees (fun s hs=>ha s (Finset.mem_biUnion.mpr
      ⟨t,Finset.mem_univ _,Finset.mem_union_left _ hs⟩))
  have h₂ (t : Fin a) : gridValue g (p t).2.1=gridValue h (p t).2.1 :=
    gridValue_agrees (fun s hs=>ha s (Finset.mem_biUnion.mpr
      ⟨t,Finset.mem_univ _,Finset.mem_union_right _ hs⟩))
  simp_rw [h₁,h₂]


variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]

/-- Literal raw-cell, same-row ordered collision, and cross-list atom sums.
These are polynomially many atoms for fixed grid dimension and list size a. -/
def rawAtoms (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) : ℚ :=
  ∑ x : X,∑ p : GridIndex b × Y,if (x,gridValue g p.1,p.2)∈F then 1 else 0

def withinAtoms (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) : ℚ :=
  ∑ x : X,∑ p : (GridIndex b × Y) × (GridIndex b × Y),
    if p.1.2=p.2.2 ∧ p.1.1≠p.2.1 ∧
      (x,gridValue g p.1.1,p.1.2)∈F ∧ (x,gridValue g p.2.1,p.2.2)∈F then 1 else 0

def distinctAxis {a : ℕ} (i : Fin d) (p : Fin a→CrossIndex b Y) : Bool :=
  decide ((∀ j j', (p j).1 i=(p j').1 i → j=j') ∧
    (∀ j j',(p j).2.1 i=(p j').2.1 i → j=j') ∧
    (∀ j j',(p j).1 i ≠ (p j').2.1 i))

omit [Fintype Y] [DecidableEq Y] in
theorem distinctAxis_exact {a : ℕ} (i : Fin d) (p : Fin a→CrossIndex b Y) :
    distinctAxis i p=true ↔ crossDisjoint i p := by
  simp [distinctAxis,crossDisjoint,Function.Injective]

def crossAtoms (F : Finset (GridCell X Y Z)) (g : GridDraw Z b)
    (x x' : X) (i : Fin d) (a : ℕ) : ℚ :=
  ∑ p : Fin a→CrossIndex b Y,
    if distinctAxis i p=true ∧ ∀ t,(x,gridValue g (p t).1,(p t).2.2)∈F ∧
      (x',gridValue g (p t).2.1,(p t).2.2)∈F then 1 else 0

omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem rawAtoms_exact (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) :
    (rawAtoms F g : ℝ)=totalRawSites F g := by
  unfold rawAtoms totalRawSites rawRowSites
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  simp only [apply_ite,Rat.cast_one,Rat.cast_zero]
  rw [←Finset.sum_filter]
  simp

omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem withinAtoms_exact (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) :
    (withinAtoms F g : ℝ)=totalWithinCollisions F g := by
  unfold withinAtoms totalWithinCollisions
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  simp only [apply_ite,Rat.cast_one,Rat.cast_zero]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul,mul_one]
  congr 1
  congr 1
  ext p
  simp [rowCollisions,rawRowSites]
  tauto

omit [Fintype X] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem crossAtoms_exact (F : Finset (GridCell X Y Z)) (g : GridDraw Z b)
    (x x' : X) (i : Fin d) (a : ℕ) :
    (crossAtoms F g x x' i a : ℝ)=(crossLists F g x x' i a).card := by
  classical
  unfold crossAtoms crossLists
  push_cast
  simp only [apply_ite,Rat.cast_one,Rat.cast_zero,distinctAxis_exact]
  rw [←Finset.sum_filter]
  simp

def gridAtomScore (F : Finset (GridCell X Y Z)) (g : GridDraw Z b)
    (a : ℕ) (B RT : ℚ) : ℚ :=
  rawAtoms F g-withinAtoms F g-
    RT*(∑ x : X,∑ x' : X,∑ i : Fin d,if x≠x' then crossAtoms F g x x' i a/B else 0)

omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem gridAtomScore_exact (F : Finset (GridCell X Y Z)) (g : GridDraw Z b)
    (a : ℕ) (B RT : ℚ) :
    (gridAtomScore F g a B RT : ℝ)=gridScore F g a B RT := by
  unfold gridAtomScore gridScore
  push_cast
  simp_rw [apply_ite,Rat.cast_div,Rat.cast_zero,rawAtoms_exact,withinAtoms_exact,crossAtoms_exact]

end SharpSparseBases.Algorithm
