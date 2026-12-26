module
public import WindowTexActualVirtualRecordAndRoundMaterial
public import WindowTexUnitOriginalPreDriverReportAccept
public import WindowTexUnitFiveRecordReplay
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Coordinates of the physical B record columns are interpreted
relative to the *entry* head of each logical tape, never to the
returned head. This is exactly Section 3 and Appendix A I4. -/
def TexActualVirtualStationaryColumns {b k g : Nat}
    (L : Nat) (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (wordAt : Fin (4*L+1)→Fin b) (entry current : TexActualVirtualRecordMaterial k g) : Prop :=
  ∀ i j,read (wordAt i) j=current.data j (texActualFixedRecordCoordinate entry L i.val j) ∧
    marked (wordAt i) j=decide (texActualFixedRecordCoordinate entry L i.val j=current.head j)

/-- The initial stationary record's mark is exactly its center. -/
theorem texActualVirtualStationaryEntryMark {b k g : Nat}
    (L : Nat) (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (wordAt : Fin (4*L+1)→Fin b) (entry : TexActualVirtualRecordMaterial k g)
    (chart : TexActualVirtualStationaryColumns L read marked wordAt entry entry)
    (i : Fin (4*L+1)) (j : Fin k) :
    marked (wordAt i) j=decide (i.val=2*L) := by
  have h := (chart i j).2
  have center := texActualFixedRecordCoordinate_center entry L j
  have equiv : (texActualFixedRecordCoordinate entry L i.val j=entry.head j)↔i.val=2*L := by
    rw [←center]
    exact texActualFixedRecordCoordinate_eq_iff entry L i.val (2*L) j
  rw [h]
  by_cases hi : i.val=2*L
  · simp only [hi,decide_true]
    exact decide_eq_true center
  · have hn : texActualFixedRecordCoordinate entry L i.val j≠entry.head j := fun hz=>hi (equiv.mp hz)
    simp only [hi,hn,decide_false]

/-- An actual five-record word family read by the unit-bank row
has the correct pre-move report and, after the literal command edit,
the correct symbols and unique exit-mark predicate in the original
five coordinates. The command is the actual original driver action,
converted by the native motion bridge; no replacement transcript is
used. The actual bank replay theorem below binds these words. -/
theorem texActualVirtualUnitEditedColumns {b k g : Nat}
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (putRecord : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (lens : ∀ w sy mk j,read (putRecord w sy mk) j=sy j ∧ marked (putRecord w sy mk) j=mk j)
    (actual : Fin 5→Fin b) (v : TexActualVirtualRecordMaterial k g)
    (entry : TexActualVirtualStationaryColumns 1 read marked actual v v)
    (cmd : OriginalPaperParallelAction k (Fin g)) :
    let received:=fun j=>((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
    let updated:=fun i=>texUnitSingleRoundRecord read putRecord (fun _=>received) (actual 2) (actual i) i
    texUnitEnteredReport read actual=texActualVirtualPreReport v ∧
    TexActualVirtualStationaryColumns 1 read marked updated v (texActualVirtualRound v cmd) := by
  intro received updated
  constructor
  · funext j
    have center:= (entry (2 : Fin 5) j).1
    change read (actual 2) j=v.data j (v.head j)
    rw [←texActualFixedRecordCoordinate_center v 1 j]
    exact center
  · intro i j
    have fields:=texUnitSingleRoundRecordFields read marked putRecord lens
      (fun _=>received) (actual 2) (actual i) i j
    have center:=texActualFixedRecordCoordinate_center v 1 j
    have isCenter : (texActualFixedRecordCoordinate v 1 i.val j=v.head j)↔i.val=2 := by
      rw [←center]
      exact texActualFixedRecordCoordinate_eq_iff v 1 i.val 2 j
    have sym : read (updated i) j=(texActualVirtualRound v cmd).data j
        (texActualFixedRecordCoordinate v 1 i.val j) := by
      change read (updated i) j=(if texActualFixedRecordCoordinate v 1 i.val j=v.head j
        then (cmd j).1 else v.data j (texActualFixedRecordCoordinate v 1 i.val j))
      have fld : read (updated i) j=(if i.val=2 then (cmd j).1 else read (actual i) j) := fields.1
      rw [fld,(entry i j).1]
      by_cases hi : i.val=2
      · rw [ite_eq_left hi,ite_eq_left (isCenter.mpr hi)]
      · rw [ite_eq_right hi,ite_eq_right (fun h=>hi (isCenter.mp h))]
    let landing:=texUnitReceivedLanding (received j).2
    have markRaw : marked (updated i) j=decide (i.val=landing.val) :=
      (texUnitReceivedRoundNewScan read marked putRecord lens actual received).1 i j
    have landed : texActualFixedRecordCoordinate v 1 landing.val j=(texActualVirtualRound v cmd).head j := by
      change v.head j+Int.ofNat (texUnitReceivedLanding (texUnitMotionFromOriginal (cmd j).2)).val-Int.ofNat (2*1)=
        v.head j+(cmd j).2.offset
      cases mv : (cmd j).2 with
      | left =>
        change v.head j+(1 : Int)-2=v.head j+(-1)
        omega
      | stay =>
        change v.head j+(2 : Int)-2=v.head j+0
        omega
      | right =>
        change v.head j+(3 : Int)-2=v.head j+1
        omega
    have iffMark : (texActualFixedRecordCoordinate v 1 i.val j=(texActualVirtualRound v cmd).head j)↔i.val=landing.val := by
      rw [←landed]
      exact texActualFixedRecordCoordinate_eq_iff v 1 i.val landing.val j
    refine ⟨sym,?_⟩
    rw [markRaw]
    by_cases hi : i.val=landing.val
    · simp only [hi,decide_true]
      exact (decide_eq_true landed).symm
    · have hn : texActualFixedRecordCoordinate v 1 i.val j≠(texActualVirtualRound v cmd).head j :=
        fun hz=>hi (iffMark.mp hz)
      simp only [hi,hn,decide_false]

/-- The actual physical ten-tick read/write bank reaches these very
updated five words at the original B coordinates. This applies the
native full replay and its actual write-at-address theorem; an
arbitrary final word family is not an input. External report/consult
and mounted dispatch remain their separately paid actual rows. -/
theorem texActualVirtualUnitBankOriginalCoordinates {q a b k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (putRecord : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (lens : ∀ w sy mk j,read (putRecord w sy mk) j=sy j ∧ marked (putRecord w sy mk) j=mk j)
    (seed : Configuration q a b) (initial : Fin 5→Fin b)
    (atEntry : seed.state=texUnitReadMode E 0 initial)
    (v : TexActualVirtualRecordMaterial k g)
    (entry : TexActualVirtualStationaryColumns 1 read marked
      (fun i=>seed.tapeB (seed.headB+Int.ofNat i.val)) v v)
    (cmd : OriginalPaperParallelAction k (Fin g)) :
    let received:=fun j=>((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
    let R:=run (texUnitFiveRecordTable E read putRecord (fun _=>received)) seed
    texUnitEnteredReport read (fun i=>seed.tapeB (seed.headB+Int.ofNat i.val))=texActualVirtualPreReport v ∧
    TexActualVirtualStationaryColumns 1 read marked
      (fun i=>(R 10).tapeB (seed.headB+Int.ofNat i.val)) v (texActualVirtualRound v cmd) := by
  intro received R
  let actual : Fin 5→Fin b := fun i=>seed.tapeB (seed.headB+Int.ofNat i.val)
  let edit := texUnitSingleRoundRecord read putRecord (fun _=>received)
  let updated : Fin 5→Fin b:=fun i=>edit (actual 2) (actual i) i
  have hChart:=texActualVirtualUnitEditedColumns read marked putRecord lens actual v entry cmd
  have replay:=texUnitFiveRecordReplay E read putRecord (fun _=>received) seed initial atEntry
  have write:=replay.2.1 5 (Nat.le_refl _)
  have image : (R 10).tapeB=texUnitWrittenTape edit (actual 2) seed.headB seed.tapeB 5 := by
    exact congrArg Configuration.tapeB write
  have columns : (fun i : Fin 5=>(R 10).tapeB (seed.headB+Int.ofNat i.val))=updated := by
    funext i
    rw [image]
    have row:=texUnitWrittenTapeAt edit (actual 2) seed.headB seed.tapeB 5 (Nat.le_refl _) i
    have paid : 4-i.val<5 := by omega
    rw [ite_eq_left paid] at row
    exact row
  refine ⟨hChart.1,?_⟩
  rw [columns]
  exact hChart.2

end TwoTapes.Physical.Preparation
