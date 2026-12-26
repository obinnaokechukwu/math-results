module
public import WindowTexActualVirtualExitRelationMaterial
public import WindowTexActualVirtualRunSavedSuffixLocalityMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- A genuine unit virtual exit and its actual measured five-column
copyback give the full permanent-tape logical result at every
integer address, including outside the five copied cells. The
latter follows from the actual one-round locality and head speed,
not an asserted physical infinite copy. -/
theorem texActualEpochUnitCloseVirtualPermanentMaterial {q a b k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (D0 : Int) (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (readB : Fin b→Fin k→Fin g×Bool) (readA : Fin a→Fin k→Fin g×Bool)
    (child finish result : Configuration q a b)
    (entry out : TexActualVirtualRecordMaterial k g)
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (zero : ∀ j,entry.head j=0)
    (exactReader : ∀ w j,readB w j=(read w j,marked w j))
    (exit : TexActualVirtualExitMaterial source 1 0 D0 read marked child finish entry out rows)
    (copied : ∀ i<5,∀ j,readA (result.tapeA ((-2:Int)+Int.ofNat i)) j=readB (finish.tapeB (D0+Int.ofNat i)) j)
    (exterior : ∀ z j,z<(-2:Int) ∨ 2<z → readA (result.tapeA z) j=(entry.data j z,decide (z=0))) :
    ∀ z j,readA (result.tapeA z) j=(out.data j z,decide (z=out.head j)) :=by
  obtain ⟨reports,actual,_events,_entryChart,exitChart⟩:=exit
  have bounds:=(texActualVirtualRunLengthAndHeadEnvelope source 1 0 entry out reports actual).2
  intro z j
  by_cases inside : (-2:Int)≤z ∧ z≤2
  · let i:=(z+2).toNat
    have date : (-2:Int)+Int.ofNat i=z :=by dsimp [i]; omega
    have small : i<5 :=by dsimp [i]; omega
    have col:=copied i small j
    rw [date,exactReader] at col
    have fields:=exitChart (⟨i,small⟩ : Fin 5) j
    change read (finish.tapeB (D0+Int.ofNat i)) j=out.data j (texActualFixedRecordCoordinate entry 1 i j) ∧
      marked (finish.tapeB (D0+Int.ofNat i)) j=decide (texActualFixedRecordCoordinate entry 1 i j=out.head j) at fields
    have coord : texActualFixedRecordCoordinate entry 1 i j=z :=by
      unfold texActualFixedRecordCoordinate
      rw [zero j]
      change 0+Int.ofNat i-2=z
      omega
    rw [coord] at fields
    exact col.trans (Prod.ext fields.1 fields.2)
  · have off : z<(-2:Int)∨2<z :=by omega
    rw [exterior z j off]
    have oldOutside : z<entry.head j-(1:Int)∨entry.head j+(1:Int)<z :=by
      rw [zero j]
      omega
    have dataHeld : out.data j z=entry.data j z :=
      texActualVirtualRunOutsideHeadEnvelopeData source 1 0 entry out reports actual j z oldOutside
    have headBounds:=bounds j
    rw [zero j] at headBounds
    change (-1:Int)≤out.head j ∧ out.head j≤1 at headBounds
    have oldMark : z≠0 :=by omega
    have newMark : z≠out.head j :=by omega
    rw [dataHeld,decide_eq_false_iff_not.mpr oldMark,decide_eq_false_iff_not.mpr newMark]

end TwoTapes.Physical.Preparation
