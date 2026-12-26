module
public import WindowTexActualVirtualRunSavedSuffixLocalityMaterial
public import WindowTexActualVirtualUnitCoordinateChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual physical first-child writeback covers its whole centered
child record. Data outside that interval are unchanged by the
physical copy and by the actual virtual m-round run. Thus the
entire parent's stationary record is the genuine exit record in
its original entry-centered coordinates, not a recentered record. -/
theorem texActualFirstCueWholeStationarySemanticMaterial {B k g:Nat}
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (L m cursor:Nat) (mFit:m≤L) (entry out:TexActualVirtualRecordMaterial k g)
    (reports:List (Fin k→Fin g))
    (actual:texActualVirtualRun source m cursor entry=some (out,reports))
    (column:Fin B→Fin k→Fin g×Bool)
    (before after:Int→Fin B) (Dp Dc:Int) :
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    (∀ i≤4*L,∀ j,column (before (Dp+Int.ofNat i)) j=
      (entry.data j (texActualFixedRecordCoordinate entry L i j),decide (i=2*L))) →
    (∀ i≤4*m,∀ j,column (before (Dc+Int.ofNat i)) j=
      (out.data j (texActualFixedRecordCoordinate entry m i j),
        decide (texActualFixedRecordCoordinate entry m i j=out.head j))) →
    (∀ i≤4*m,∀ j,column (after (Dleft+Int.ofNat i)) j=column (before (Dc+Int.ofNat i)) j) →
    (∀ z,(∀ i≤4*m,z≠Dleft+Int.ofNat i)→∀ j,column (after z) j=column (before z) j) →
    ∀ i≤4*L,∀ j,column (after (Dp+Int.ofNat i)) j=
      (out.data j (texActualFixedRecordCoordinate entry L i j),
        decide (texActualFixedRecordCoordinate entry L i j=out.head j)) :=by
  intro Dleft parent child written exterior i hi j
  let offset:=2*L-2*m
  have offs:offset+2*m=2*L:=Nat.sub_add_cancel (Nat.mul_le_mul_left 2 mFit)
  have offsZ:=congrArg Int.ofNat offs
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at offsZ
  have leftEq:Dleft=Dp+Int.ofNat offset:=by
    dsimp only [Dleft]
    simp only [Int.ofNat_eq_natCast,Int.natCast_mul]
    omega
  by_cases within:offset≤i∧i≤offset+4*m
  · let t:=i-offset
    have ht:t≤4*m:=by dsimp only [t]; omega
    have it:offset+t=i:=Nat.add_sub_of_le within.1
    have itZ:=congrArg Int.ofNat it
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at itZ
    have pos:Dp+Int.ofNat i=Dleft+Int.ofNat t:=by
      rw [leftEq]
      simp only [Int.ofNat_eq_natCast]
      omega
    have coord:texActualFixedRecordCoordinate entry m t j=texActualFixedRecordCoordinate entry L i j:=by
      unfold texActualFixedRecordCoordinate
      simp only [Int.ofNat_eq_natCast,Int.natCast_mul]
      omega
    rw [pos,written t ht j,child t ht j,coord]
  · have outside: i<offset ∨ offset+4*m<i:=by omega
    have off:∀ t≤4*m,Dp+Int.ofNat i≠Dleft+Int.ofNat t:=by
      intro t ht eq
      rw [leftEq] at eq
      simp only [Int.ofNat_eq_natCast] at eq
      rcases outside with lo|up <;> omega
    have envelope:= (texActualVirtualRunLengthAndHeadEnvelope source m cursor entry out reports actual).2 j
    simp only [Int.ofNat_eq_natCast] at envelope
    have outsideLogical:texActualFixedRecordCoordinate entry L i j<entry.head j-(m:Int) ∨
        entry.head j+(m:Int)<texActualFixedRecordCoordinate entry L i j:=by
      unfold texActualFixedRecordCoordinate
      simp only [Int.ofNat_eq_natCast,Int.natCast_mul]
      rcases outside with lo|up
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have data:=texActualVirtualRunOutsideHeadEnvelopeData source m cursor entry out reports actual j
      (texActualFixedRecordCoordinate entry L i j) outsideLogical
    have oldOff:i≠2*L:=by
      dsimp only [offset] at outside
      omega
    have newOff:texActualFixedRecordCoordinate entry L i j≠out.head j:=by
      intro eq
      rcases outsideLogical with lo|up <;> omega
    rw [exterior _ off j,parent i hi j,decide_eq_false oldOff,decide_eq_false newOff,data]

end TwoTapes.Physical.Preparation
