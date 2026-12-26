module
public import WindowTexActualVirtualUnitCoordinateChartMaterial
public import WindowTexActualVirtualRunBlockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual prior virtual prefix of a parent record has length
done. If the next child length m fits the remaining parent budget,
the unchanged entry-centered 4L+1 physical coordinates contain
both 2m-side margins around each current actual head. The current
unique marked center is derived from the true station chart. -/
theorem texActualLateCodeThreeParentCenterFromPrefixMaterial {b k g:Nat}
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (L m done start:Nat)
    (parentEntry entry:TexActualVirtualRecordMaterial k g) (rows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source done start parentEntry=some (entry,rows))
    (remaining:done+m≤L)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool) (wordAt:Fin (4*L+1)→Fin b)
    (chart:TexActualVirtualStationaryColumns L read marked wordAt parentEntry entry) :
    let center:=fun j=>(Int.ofNat (2*L)+entry.head j-parentEntry.head j).toNat
    (∀ j,2*m≤center j ∧ center j+2*m≤4*L ∧
      texActualFixedRecordCoordinate parentEntry L (center j) j=entry.head j) ∧
    ∀ i j,marked (wordAt i) j=decide (i.val=center j) := by
  intro center
  have budget:Int.ofNat done+Int.ofNat m≤Int.ofNat L:=calc
    _=Int.ofNat (done+m):=Int.ofNat_add_ofNat _ _
    _≤_:=Int.ofNat_le.mpr remaining
  have two (x:Nat):Int.ofNat (2*x)=Int.ofNat x+Int.ofNat x:=by
    calc
      _=Int.ofNat (x+x):=congrArg Int.ofNat (by omega)
      _=_:=(Int.ofNat_add_ofNat _ _).symm
  have twoL:=two L
  have twoM:=two m
  have fourL:Int.ofNat (4*L)=Int.ofNat L+Int.ofNat L+Int.ofNat L+Int.ofNat L:=by
    calc
      _=Int.ofNat (2*L+2*L):=congrArg Int.ofNat (by omega)
      _=Int.ofNat (2*L)+Int.ofNat (2*L):=(Int.ofNat_add_ofNat _ _).symm
      _=_:=by rw [twoL]; omega
  have nonnegM:0≤Int.ofNat m:=Int.natCast_nonneg _
  have nonnegDone:0≤Int.ofNat done:=Int.natCast_nonneg _
  have bounds (j:Fin k):2*m≤center j ∧ center j+2*m≤4*L ∧
      texActualFixedRecordCoordinate parentEntry L (center j) j=entry.head j := by
    have envelope:= (texActualVirtualRunLengthAndHeadEnvelope source done start parentEntry entry rows actual).2 j
    have lo:Int.ofNat (2*m)≤Int.ofNat (2*L)+entry.head j-parentEntry.head j:=by omega
    have hi:Int.ofNat (2*L)+entry.head j-parentEntry.head j+Int.ofNat (2*m)≤Int.ofNat (4*L):=by omega
    have nonneg:0≤Int.ofNat (2*L)+entry.head j-parentEntry.head j:=by omega
    have cast:Int.ofNat (center j)=Int.ofNat (2*L)+entry.head j-parentEntry.head j:=
      Int.toNat_of_nonneg nonneg
    refine ⟨?_,?_,?_⟩
    · apply Int.ofNat_le.mp
      change Int.ofNat (2*m)≤Int.ofNat (center j)
      rw [cast]
      exact lo
    · apply Int.ofNat_le.mp
      calc
        Int.ofNat (center j+2*m)=Int.ofNat (center j)+Int.ofNat (2*m):=(Int.ofNat_add_ofNat _ _).symm
        _≤Int.ofNat (4*L):=by rw [cast]; exact hi
    · unfold texActualFixedRecordCoordinate
      rw [cast]
      omega
  refine ⟨bounds,?_⟩
  intro i j
  have actualMark:marked (wordAt i) j=decide (texActualFixedRecordCoordinate parentEntry L i.val j=entry.head j):=
    (chart i j).2
  rw [actualMark,←(bounds j).2.2]
  by_cases same:i.val=center j
  · rw [same]
    simp
  · have neq:texActualFixedRecordCoordinate parentEntry L i.val j≠
        texActualFixedRecordCoordinate parentEntry L (center j) j:=
      fun eq=>same ((texActualFixedRecordCoordinate_eq_iff parentEntry L i.val (center j) j).mp eq)
    rw [decide_eq_false same,decide_eq_false neq]

end TwoTapes.Physical.Preparation
