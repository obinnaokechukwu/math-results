module
public import WindowTexActualVirtualRunSavedSuffixLocalityMaterial
public import WindowTexActualVirtualRunBlockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual child interval (4m+1 columns around its entering
head) is written back into the parent stationary window at its
actual old center. Every uncopied parent lane word is physically
preserved and lies outside the genuine child virtual head
envelope. This constructs the new parent chart, without an
assumed final virtual record or another transcript. -/
theorem texActualLateCodeThreeParentStationaryVirtualChartMaterial {k g:Nat}
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (L m cursor:Nat) (parentEntry entry out:TexActualVirtualRecordMaterial k g)
    (rows:List (Fin k→Fin g)) (actual:texActualVirtualRun source m cursor entry=some (out,rows))
    (center:Fin k→Nat) (left:∀ j,2*m≤center j) (_right:∀ j,center j+2*m≤4*L)
    (centerEq:∀ j,texActualFixedRecordCoordinate parentEntry L (center j) j=entry.head j)
    (oldWord newWord:Nat→Fin k→Fin g×Bool)
    (prior:∀ i≤4*L,∀ j,oldWord i j=
      (entry.data j (texActualFixedRecordCoordinate parentEntry L i j),
        decide (texActualFixedRecordCoordinate parentEntry L i j=entry.head j)))
    (copied:∀ j i,i<4*m+1→newWord (center j-2*m+i) j=
      (out.data j (texActualFixedRecordCoordinate entry m i j),
        decide (texActualFixedRecordCoordinate entry m i j=out.head j)))
    (untouched:∀ j i,i≤4*L→(∀ t<4*m+1,i≠center j-2*m+t)→newWord i j=oldWord i j) :
    ∀ i≤4*L,∀ j,newWord i j=
      (out.data j (texActualFixedRecordCoordinate parentEntry L i j),
        decide (texActualFixedRecordCoordinate parentEntry L i j=out.head j)) := by
  intro i hi j
  by_cases hit:∃ t<4*m+1,i=center j-2*m+t
  · obtain ⟨t,ht,atColumn⟩:=hit
    have coord:texActualFixedRecordCoordinate entry m t j=texActualFixedRecordCoordinate parentEntry L i j := by
      have balance:i+2*m=center j+t := by rw [atColumn]; have := left j; omega
      have cast:Int.ofNat i+Int.ofNat (2*m)=Int.ofNat (center j)+Int.ofNat t:=by
        calc
          _=Int.ofNat (i+2*m):=Int.ofNat_add_ofNat _ _
          _=Int.ofNat (center j+t):=congrArg Int.ofNat balance
          _=_:=(Int.ofNat_add_ofNat _ _).symm
      have atCenter:entry.head j=parentEntry.head j+Int.ofNat (center j)-Int.ofNat (2*L):=(centerEq j).symm
      unfold texActualFixedRecordCoordinate
      rw [atCenter]
      omega
    rw [atColumn, copied j t ht]
    rw [coord,←atColumn]
  · have miss:∀ t<4*m+1,i≠center j-2*m+t:=fun t ht eq=>hit ⟨t,ht,eq⟩
    have side:i+2*m<center j ∨ center j+2*m<i := by
      have lower:=left j
      by_cases early:i<center j-2*m
      · exact Or.inl (by omega)
      · apply Or.inr
        by_contra no
        let t:=i-(center j-2*m)
        have ht:t<4*m+1:=by dsimp [t]; omega
        exact miss t ht (by dsimp [t]; omega)
    let z:=texActualFixedRecordCoordinate parentEntry L i j
    have centerAt:entry.head j=parentEntry.head j+Int.ofNat (center j)-Int.ofNat (2*L):=(centerEq j).symm
    have zCoord:z=parentEntry.head j+Int.ofNat i-Int.ofNat (2*L):=rfl
    have away:z<entry.head j-Int.ofNat m ∨ entry.head j+Int.ofNat m<z := by
      have wide:Int.ofNat m≤Int.ofNat (2*m):=Int.ofNat_le.mpr (by omega)
      rcases side with early|late
      · have cast:Int.ofNat i+Int.ofNat (2*m)<Int.ofNat (center j):=calc
          _=Int.ofNat (i+2*m):=Int.ofNat_add_ofNat _ _
          _<_:=Int.ofNat_lt.mpr early
        exact Or.inl (by omega)
      · have cast:Int.ofNat (center j)+Int.ofNat (2*m)<Int.ofNat i:=calc
          _=Int.ofNat (center j+2*m):=Int.ofNat_add_ofNat _ _
          _<_:=Int.ofNat_lt.mpr late
        exact Or.inr (by omega)
    have unchanged:=texActualVirtualRunOutsideHeadEnvelopeData source m cursor entry out rows actual j z away
    have envelope:entry.head j-Int.ofNat m≤out.head j ∧ out.head j≤entry.head j+Int.ofNat m:=
      (texActualVirtualRunLengthAndHeadEnvelope source m cursor entry out rows actual).2 j
    have mNonneg:0≤Int.ofNat m:=Int.natCast_nonneg _
    have noOld:z≠entry.head j:=by rcases away with lo|hi2 <;> omega
    have noNew:z≠out.head j:=by rcases away with lo|hi2 <;> omega
    rw [untouched j i hi miss,prior i hi j]
    change (entry.data j z,decide (z=entry.head j))=(out.data j z,decide (z=out.head j))
    rw [unchanged,decide_eq_false noOld,decide_eq_false noNew]

end TwoTapes.Physical.Preparation
