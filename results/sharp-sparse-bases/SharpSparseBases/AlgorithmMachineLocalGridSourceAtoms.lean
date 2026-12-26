module
public import SharpSparseBases.AlgorithmMachineLocalGridPlan
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridLocalPlan
open scoped BigOperators
universe u
variable {d L:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  {S:GridSupports Z b} [DecidableEq (GridCell X Y Z)]

def rawCells (x:X) (p:GridIndex b) (y:Y):Fin 1→CellIndices X Y b:=fun _=>(x,p,y)

theorem rawCells_mem (x:X) (p:GridIndex b) (y:Y) (j:Fin 1) (i:Fin d):
    (⟨i,(rawCells x p y j).2.1 i⟩:GridSlot b)∈tupleSlots p := by
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem rawMean_eq (F:Finset (GridCell X Y Z)) (base:SupportAssignment S) (x:X) (p:GridIndex b) (y:Y):
    localFiniteMean S (tupleSlots p) base (atomPredicate F (rawCells x p y) true)=
    localFiniteMean S (tupleSlots p) base (fun g=>if (x,gridValue (supportGrid g) p,y)∈F then 1 else 0) := by
  congr 1
  funext g
  simp [atomPredicate,rawCells]

def withinCells (x:X) (p q:GridIndex b×Y):Fin 2→CellIndices X Y b:=
  fun j=>if j=0 then (x,p.1,p.2) else (x,q.1,q.2)

theorem withinCells_mem (x:X) (p q:GridIndex b×Y) (j:Fin 2) (i:Fin d):
    (⟨i,(withinCells x p q j).2.1 i⟩:GridSlot b)∈tupleSlots p.1∪tupleSlots q.1 := by
  by_cases hj:j=0
  · apply Finset.mem_union_left
    simp only [withinCells,hj,ite_true]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · apply Finset.mem_union_right
    simp only [withinCells,hj,ite_false]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem withinMean_eq [DecidableEq Y] (F:Finset (GridCell X Y Z)) (base:SupportAssignment S) (x:X)
    (p q:GridIndex b×Y):
    localFiniteMean S (tupleSlots p.1∪tupleSlots q.1) base (atomPredicate F (withinCells x p q) (decide (p.2=q.2 ∧ p.1≠q.1)))=
    localFiniteMean S (tupleSlots p.1∪tupleSlots q.1) base
      (fun g=>if p.2=q.2 ∧ p.1≠q.1 ∧ (x,gridValue (supportGrid g) p.1,p.2)∈F ∧
        (x,gridValue (supportGrid g) q.1,q.2)∈F then 1 else 0) := by
  congr 1
  funext g
  have hh:(∀j:Fin 2,((withinCells x p q j).1,gridValue (supportGrid g) (withinCells x p q j).2.1,(withinCells x p q j).2.2)∈F) ↔
      (x,gridValue (supportGrid g) p.1,p.2)∈F ∧ (x,gridValue (supportGrid g) q.1,q.2)∈F := by
    constructor
    · intro H;exact ⟨by simpa [withinCells] using H 0,by simpa [withinCells] using H 1⟩
    · rintro ⟨h₁,h₂⟩ j
      by_cases hj:j=0 <;> simp [withinCells,hj,h₁,h₂]
  simp only [atomPredicate,decide_eq_true_eq,hh]
  simp [and_assoc]

def crossCells {a:ℕ} (x x':X) (p:Fin a→CrossIndex b Y):Fin (a*2)→CellIndices X Y b :=
  fun j=>let q:Fin a×Fin 2:=finProdFinEquiv.symm j
  if q.2=0 then (x,(p q.1).1,(p q.1).2.2) else (x',(p q.1).2.1,(p q.1).2.2)

theorem crossCells_mem {a:ℕ} (x x':X) (p:Fin a→CrossIndex b Y) (j:Fin (a*2)) (i:Fin d):
    (⟨i,(crossCells x x' p j).2.1 i⟩:GridSlot b)∈crossSlots p := by
  unfold crossSlots
  apply Finset.mem_biUnion.mpr
  let q:Fin a×Fin 2:=finProdFinEquiv.symm j
  refine ⟨q.1,Finset.mem_univ _,?_⟩
  by_cases h:q.2=0
  · apply Finset.mem_union_left
    change (⟨i, (if q.2=0 then (x,(p q.1).1,(p q.1).2.2) else (x',(p q.1).2.1,(p q.1).2.2)).2.1 i⟩:GridSlot b)∈tupleSlots (p q.1).1
    rw [ite_eq_left h]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · apply Finset.mem_union_right
    change (⟨i, (if q.2=0 then (x,(p q.1).1,(p q.1).2.2) else (x',(p q.1).2.1,(p q.1).2.2)).2.1 i⟩:GridSlot b)∈tupleSlots (p q.1).2.1
    rw [ite_eq_right h]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem crossMean_eq {a:ℕ} (F:Finset (GridCell X Y Z)) (base:SupportAssignment S)
    (x x':X) (i:Fin d) (p:Fin a→CrossIndex b Y):
    localFiniteMean S (crossSlots p) base (atomPredicate F (crossCells x x' p) (distinctAxis i p))=
    localFiniteMean S (crossSlots p) base
      (fun g=>if distinctAxis i p=true ∧ ∀ t,
        (x,gridValue (supportGrid g) (p t).1,(p t).2.2)∈F ∧
        (x',gridValue (supportGrid g) (p t).2.1,(p t).2.2)∈F then 1 else 0) := by
  congr 1
  funext g
  have hh:(∀j:Fin (a*2),((crossCells x x' p j).1,gridValue (supportGrid g) (crossCells x x' p j).2.1,(crossCells x x' p j).2.2)∈F) ↔
      (∀ t:Fin a,(x,gridValue (supportGrid g) (p t).1,(p t).2.2)∈F ∧
        (x',gridValue (supportGrid g) (p t).2.1,(p t).2.2)∈F) := by
    constructor
    · intro H t
      exact ⟨by simpa [crossCells] using H (finProdFinEquiv (t,(0:Fin 2))),
        by simpa [crossCells] using H (finProdFinEquiv (t,(1:Fin 2)))⟩
    · intro H j
      let q:Fin a×Fin 2:=finProdFinEquiv.symm j
      by_cases h:q.2=0
      · simpa only [crossCells,show finProdFinEquiv.symm j=q from rfl,h,ite_true] using (H q.1).1
      · simpa only [crossCells,show finProdFinEquiv.symm j=q from rfl,h,ite_false] using (H q.1).2
  simp only [atomPredicate,hh]

end SharpSparseBases.Algorithm.Binary.GridLocalPlan
