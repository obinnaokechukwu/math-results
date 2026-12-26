module
public import SharpSparseBases.WeightedGrid
import Mathlib.Tactic

/-! # Actual coordinate deletion on the weighted grid cell -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}

/-- Sum tags retain the actual value of each dependent coordinate.  A
homogeneous codomain avoids implicit transports between alphabet types. -/
abbrev GridAxisValue (X Y : Type u) (Z : Fin d→Type u) := X ⊕ (Y ⊕ (Σ i,Z i))

def gridCellTuple (p : GridCell X Y Z) : Fin (d+2)→GridAxisValue X Y Z :=
  Fin.cases (.inl p.1) (Fin.lastCases (.inr (.inl p.2.2)) (fun i=>.inr (.inr ⟨i,p.2.1 i⟩)))

@[simp] theorem gridCellTuple_row (p : GridCell X Y Z) :
    gridCellTuple p 0=.inl p.1 := rfl
@[simp] theorem gridCellTuple_middle (p : GridCell X Y Z) (i : Fin d) :
    gridCellTuple p i.castSucc.succ=.inr (.inr ⟨i,p.2.1 i⟩) := by
  simp [gridCellTuple]
@[simp] theorem gridCellTuple_last (p : GridCell X Y Z) :
    gridCellTuple p (Fin.last (d+1))=.inr (.inl p.2.2) := by
  simp [gridCellTuple,←Fin.succ_last]

/-- Genuine grid-cell projection removing a single literal coordinate. -/
def gridDelete (i : Fin (d+2)) (p : GridCell X Y Z) :=
  deleteCoordinate i (gridCellTuple p)


theorem linePacking_grid_partialLatin (E : C→Finset (GridCell X Y Z))
    (h : ∀ c,LinePacking (fun i=>gridDelete (X:=X) (Y:=Y) (Z:=Z) i) (E c)) :
    PartialGridLatin E := by
  classical
  constructor
  · intro c x z y y' hy hy'
    have he : gridDelete (Fin.last (d+1)) (x,z,y)=gridDelete (Fin.last (d+1)) (x,z,y') := by
      funext j
      obtain ⟨j,hj⟩ := j
      refine Fin.cases ?_ (fun j=>?_) j hj
      · intro _
        rfl
      · refine Fin.lastCases ?_ (fun i=>?_) j
        · intro hne
          exact (hne (Fin.succ_last _)).elim
        · intro _
          simp [gridDelete,deleteCoordinate]
    exact congrArg (fun p : GridCell X Y Z=>p.2.2) (h c _ hy hy' he)
  · intro c x x' z y hy hy'
    have he : gridDelete 0 (x,z,y)=gridDelete 0 (x',z,y) := by
      funext j
      obtain ⟨j,hj⟩ := j
      refine Fin.cases ?_ (fun j=>?_) j hj
      · intro hne
        exact (hne rfl).elim
      · intro _
        rfl
    exact congrArg (fun p : GridCell X Y Z=>p.1) (h c _ hy hy' he)
  · intro c x y z z' i hy hy' hz
    have he : gridDelete i.castSucc.succ (x,z,y)=gridDelete i.castSucc.succ (x,z',y) := by
      funext j
      obtain ⟨j,hj⟩ := j
      refine Fin.cases ?_ (fun j=>?_) j hj
      · intro _
        rfl
      · refine Fin.lastCases ?_ (fun k=>?_) j
        · intro _
          simp [gridDelete,deleteCoordinate]
        · intro hne
          have hk : k≠i := fun h=>hne (by rw [h])
          simp [gridDelete,deleteCoordinate,hz k hk]
    exact congrFun (congrArg (fun p : GridCell X Y Z=>p.2.1) (h c _ hy hy' he)) i

end SharpSparseBases
