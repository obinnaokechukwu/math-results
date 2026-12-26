module

public import WindowTexActualStaticContinuationMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One once-allocated numeric future range of the actual global
table. Its terminal may dispatch to a different already-reserved
global mode. The range, size, and table are all independent of
epoch width, commands and paid clock. -/
structure TexActualEpochStaticBankMaterial (q extra a b : Nat) where
  size : Nat
  offset : Nat
  fit : offset+size≤extra
  table : Table size a b
  entry : Fin size
  terminal : Fin size
  next : Fin (q+extra)

def texActualEpochStaticBankModeMaterial {q extra a b : Nat} (D : TexActualEpochStaticBankMaterial q extra a b)
    (i : Fin D.size) : Fin (q+extra) :=
  phaseSpliceNewMode q (⟨D.offset+i.val,by have fit := D.fit; have := i.isLt; omega⟩ : Fin extra)

theorem texActualEpochStaticBankModeValMaterial {q extra a b : Nat} (D : TexActualEpochStaticBankMaterial q extra a b)
    (i : Fin D.size) : (texActualEpochStaticBankModeMaterial D i).val=q+D.offset+i.val := by
  change q+(D.offset+i.val)=_
  omega

theorem texActualEpochStaticBankModeInjectiveMaterial {q extra a b : Nat}
    (D : TexActualEpochStaticBankMaterial q extra a b) :
    Function.Injective (texActualEpochStaticBankModeMaterial D) := by
  intro i j eq
  apply Fin.ext
  have value := congrArg Fin.val eq
  rw [texActualEpochStaticBankModeValMaterial,texActualEpochStaticBankModeValMaterial] at value
  omega

/-- Exact raw static row, including one real stationary terminal
dispatch row; all other rows are the original bank instructions. -/
def texActualEpochStaticBankRowMaterial {q extra a b : Nat} (D : TexActualEpochStaticBankMaterial q extra a b)
    (i : Fin D.size) (x : Fin a) (y : Fin b) : Instruction (q+extra) a b :=
  if i=D.terminal then ⟨D.next,x,y,.stay,.stay⟩ else
    let row := D.table i x y
    ⟨texActualEpochStaticBankModeMaterial D row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩

def texActualEpochStaticBankFutureMaterial {q extra a b : Nat} (D : TexActualEpochStaticBankMaterial q extra a b)
    (fallback : Fin extra→Fin a→Fin b→Instruction (q+extra) a b) :
    Fin extra→Fin a→Fin b→Instruction (q+extra) a b :=
  fun z x y=> if h : D.offset≤z.val ∧ z.val<D.offset+D.size then
    texActualEpochStaticBankRowMaterial D ⟨z.val-D.offset,by omega⟩ x y
    else fallback z x y

def texActualEpochStaticBankListFutureMaterial {q extra a b : Nat}
    (banks : List (TexActualEpochStaticBankMaterial q extra a b))
    (fallback : Fin extra→Fin a→Fin b→Instruction (q+extra) a b) :
    Fin extra→Fin a→Fin b→Instruction (q+extra) a b :=
  match banks with
  | []=>fallback
  | D::rest=>texActualEpochStaticBankFutureMaterial D (texActualEpochStaticBankListFutureMaterial rest fallback)

def TexActualEpochBankRangesDisjointMaterial {q extra a b : Nat}
    (banks : List (TexActualEpochStaticBankMaterial q extra a b)) : Prop :=
  banks.Pairwise (fun D E=>D.offset+D.size≤E.offset ∨ E.offset+E.size≤D.offset)

/-- Each exact finite range in the one global future receives its
own original row even in the presence of all other epoch banks. -/
theorem texActualEpochStaticBankListFutureExactMaterial {q extra a b : Nat}
    (banks : List (TexActualEpochStaticBankMaterial q extra a b))
    (fallback : Fin extra→Fin a→Fin b→Instruction (q+extra) a b)
    (separate : TexActualEpochBankRangesDisjointMaterial banks)
    (D : TexActualEpochStaticBankMaterial q extra a b) (present : D∈banks)
    (i : Fin D.size) (x : Fin a) (y : Fin b) :
    let z : Fin extra := ⟨D.offset+i.val,by have fit := D.fit; have := i.isLt; omega⟩
    texActualEpochStaticBankListFutureMaterial banks fallback z x y=texActualEpochStaticBankRowMaterial D i x y := by
  intro z
  induction banks with
  | nil => simp at present
  | cons E rest ih =>
    have dis := List.pairwise_cons.mp separate
    rcases List.mem_cons.mp present with same | later
    · subst E
      have inRange : D.offset≤z.val ∧ z.val<D.offset+D.size := by
        have := i.isLt
        dsimp [z]
        omega
      unfold texActualEpochStaticBankListFutureMaterial texActualEpochStaticBankFutureMaterial
      rw [dite_eq_left inRange]
      have index : (⟨z.val-D.offset,by omega⟩ : Fin D.size)=i := by
        apply Fin.ext
        dsimp [z]
        omega
      rw [index]
    · have range := dis.1 D later
      have outside : ¬(E.offset≤z.val ∧ z.val<E.offset+E.size) := by
        have := i.isLt
        dsimp [z]
        rcases range with h|h <;> omega
      unfold texActualEpochStaticBankListFutureMaterial texActualEpochStaticBankFutureMaterial
      rw [dite_eq_right outside]
      exact ih dis.2 later

theorem texActualEpochStaticBankGlobalExactRowMaterial {q extra a b : Nat}
    (old : Table q a b)
    (banks : List (TexActualEpochStaticBankMaterial q extra a b))
    (fallback : Fin extra→Fin a→Fin b→Instruction (q+extra) a b)
    (separate : TexActualEpochBankRangesDisjointMaterial banks)
    (D : TexActualEpochStaticBankMaterial q extra a b) (present : D∈banks)
    (i : Fin D.size) (x : Fin a) (y : Fin b) :
    texActualStaticContinuationMaterial old (texActualEpochStaticBankListFutureMaterial banks fallback)
      (texActualEpochStaticBankModeMaterial D i) x y=texActualEpochStaticBankRowMaterial D i x y := by
  unfold texActualEpochStaticBankModeMaterial
  rw [texActualStaticContinuationNewRowMaterial]
  exact texActualEpochStaticBankListFutureExactMaterial banks fallback separate D present i x y

end TwoTapes.Physical.Preparation
