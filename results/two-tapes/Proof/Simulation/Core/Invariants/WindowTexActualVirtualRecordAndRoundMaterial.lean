module
public import TrailingOriginalPaperPhysicalPrePort
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Literal virtual tape symbols and current heads, as in Section 2.
This is a new explicit mathematical record of the manuscript model,
not an alias for any unlocated historical I4 declaration. -/
structure TexActualVirtualRecordMaterial (k g : Nat) where
  data : Fin k→Int→Fin g
  head : Fin k→Int

/-- Section 2: the tuple of symbols is supplied before the command. -/
def texActualVirtualPreReport {k g : Nat} (v : TexActualVirtualRecordMaterial k g) :
    Fin k→Fin g := fun j=>v.data j (v.head j)

/-- Section 2: write at the old scanned address, then make that same
tape's independent signed unit move. No other cell is changed. -/
def texActualVirtualRound {k g : Nat} (v : TexActualVirtualRecordMaterial k g)
    (cmd : OriginalPaperParallelAction k (Fin g)) : TexActualVirtualRecordMaterial k g :=
  ⟨fun j z=>if z=v.head j then (cmd j).1 else v.data j z,
    fun j=>v.head j+(cmd j).2.offset⟩

theorem texActualVirtualRoundWritten {k g : Nat} (v : TexActualVirtualRecordMaterial k g)
    (cmd : OriginalPaperParallelAction k (Fin g)) (j : Fin k) :
    (texActualVirtualRound v cmd).data j (v.head j)=(cmd j).1 := by
  exact ite_eq_left rfl

theorem texActualVirtualRoundOtherCell {k g : Nat} (v : TexActualVirtualRecordMaterial k g)
    (cmd : OriginalPaperParallelAction k (Fin g)) (j : Fin k) (z : Int) (away : z≠v.head j) :
    (texActualVirtualRound v cmd).data j z=v.data j z := by
  exact ite_eq_right away

theorem texActualVirtualRoundHeadUnitSpeed {k g : Nat} (v : TexActualVirtualRecordMaterial k g)
    (cmd : OriginalPaperParallelAction k (Fin g)) (j : Fin k) :
    v.head j-1≤(texActualVirtualRound v cmd).head j ∧
      (texActualVirtualRound v cmd).head j≤v.head j+1 := by
  change v.head j-1≤v.head j+(cmd j).2.offset ∧
    v.head j+(cmd j).2.offset≤v.head j+1
  cases move : (cmd j).2 <;> (simp only [TwoTapes.StagedDecoder.Motion.offset]; omega)

/-- Section 3: consume one actual contiguous command interval in
chronological order. Failure to supply a command is not defaulted.
The emitted report of each round is from its own pre-write record. -/
def texActualVirtualRun {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) :
    Nat→Nat→TexActualVirtualRecordMaterial k g→
      Option (TexActualVirtualRecordMaterial k g × List (Fin k→Fin g))
  | 0, _, v => some (v,[])
  | n+1, start, v =>
    match source start with
    | none => none
    | some cmd =>
      (texActualVirtualRun source n (start+1) (texActualVirtualRound v cmd)).map
        (fun (last,rows)=> (last,texActualVirtualPreReport v :: rows))

/-- A real supplied command contributes exactly its own pre-move
report once; no post-move reply or future command supplies that value. -/
theorem texActualVirtualRunSucc {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (n start : Nat) (v last : TexActualVirtualRecordMaterial k g)
    (cmd : OriginalPaperParallelAction k (Fin g)) (rows : List (Fin k→Fin g))
    (present : source start=some cmd)
    (tail : texActualVirtualRun source n (start+1) (texActualVirtualRound v cmd)=some (last,rows)) :
    texActualVirtualRun source (n+1) start v=some (last,texActualVirtualPreReport v::rows) := by
  simp only [texActualVirtualRun,present,tail,Option.map_some]

/-- The interval transported by a block of length L remains centered
at its entering virtual heads, even after its writes and moves. -/
def texActualFixedRecordCoordinate {k g : Nat}
    (entry : TexActualVirtualRecordMaterial k g) (L i : Nat) (j : Fin k) : Int :=
  entry.head j+Int.ofNat i-Int.ofNat (2*L)

/-- Distinct columns in the unchanged entry-centered interval have
distinct virtual coordinates, including when its new mark moved. -/
theorem texActualFixedRecordCoordinate_eq_iff {k g : Nat}
    (entry : TexActualVirtualRecordMaterial k g) (L i n : Nat) (j : Fin k) :
    texActualFixedRecordCoordinate entry L i j=texActualFixedRecordCoordinate entry L n j ↔ i=n := by
  constructor
  · intro h
    unfold texActualFixedRecordCoordinate at h
    have cast : Int.ofNat i=Int.ofNat n := by omega
    exact Int.ofNat.inj cast
  · intro h
    rw [h]

theorem texActualFixedRecordCoordinate_center {k g : Nat}
    (entry : TexActualVirtualRecordMaterial k g) (L : Nat) (j : Fin k) :
    texActualFixedRecordCoordinate entry L (2*L) j=entry.head j := by
  unfold texActualFixedRecordCoordinate
  omega

end TwoTapes.Physical.Preparation
