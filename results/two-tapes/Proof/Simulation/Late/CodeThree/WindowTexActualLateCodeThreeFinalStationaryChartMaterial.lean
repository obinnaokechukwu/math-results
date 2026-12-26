module
public import WindowTexActualOuterPreparedUnitReaderFieldsMaterial
public import WindowTexActualOuterASelectedCountCodecMaterial
public import WindowTexActualVirtualExitRelationMaterial
public import WindowTexActualLateCodeThreeParentStationaryVirtualChartMaterial
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
public import WindowTexOriginalWindowCopybackActualLaneFields
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The datum physically read by the selected code3 readback after
the two actual caller echo rows is the very same virtual-exit
record of the strict child. The actual selected U.keepB reader and
nested stationary word are linked by the native exact reader
factor. No regenerated report or alternate child record. -/
theorem texActualLateCodeThreeChildVirtualDatumMaterial {Q a b r p pa pb h k g:Nat}
    (hA:0<ConsumedPackedA a) (hrA:0<r) (hb:0<b) (hp:0<p)
    (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<h)
    (raw:UnaryCountCodec (ConsumedPackedA a) b pa pb)
    (E:Fin p≃(Fin k→Fin g×Bool))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (m cursor:Nat) (D0:Int)
    (child finish after:Configuration Q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (entry out:TexActualVirtualRecordMaterial k g)
    (rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (held:after.tapeB=finish.tapeB) :
    let gr:=texEpochRecordGuidePos hg
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    TexActualVirtualExitMaterial source m cursor D0 read marked child finish entry out rows →
    ∀ i:Fin (4*m+1),∀ j:Fin k,
      E (stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
        (stationarySlotOld gr (after.tapeB (D0+Int.ofNat i.val))))))) j=
      (out.data j (texActualFixedRecordCoordinate entry m i.val j),
        decide (texActualFixedRecordCoordinate entry m i.val j=out.head j)) := by
  intro gr base U V read marked actual i j
  obtain ⟨_,_,_,_,chart⟩:=actual
  let w:=finish.tapeB (D0+Int.ofNat i.val)
  have fields:=texActualOuterPreparedUnitReaderFieldsMaterial hA hrA hb hp hd hr hg raw E w j
  have actualRead:read w j=(E (stationaryTaggedSlotData hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr w))))) j).1:=fields.1
  have actualMark:marked w j=(E (stationaryTaggedSlotData hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr w))))) j).2:=fields.2.1
  rw [held]
  apply Prod.ext
  · exact actualRead.symm.trans (chart i j).1
  · exact actualMark.symm.trans (chart i j).2

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- On the actual selected strict child return, the original parent
stationary chart and authored old mark select the actual center.
The measured full physical post run supplies copied and untouched
stationary words. Bind their child datum to the same actual virtual
exit, and derive the final parent stationary chart at the attained
physical run. This is the actual next-slot logical content, not a
future chart assumption. -/
theorem texActualLateCodeThreeFinalStationaryChartMaterial {Q a b r p pa pb h k g:Nat}
    (hA:0<ConsumedPackedA a) (hrA:0<r) (hb:0<b) (hp:0<p)
    (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<h)
    (raw:UnaryCountCodec (ConsumedPackedA a) b pa pb)
    (E:Fin p≃TexOriginalLogicalRecord k g)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (L m cursor paid:Nat) (D0 D:Int)
    (S:Table Q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (child finish before:Configuration Q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (parentEntry entry out:TexActualVirtualRecordMaterial k g)
    (rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (held:before.tapeB=finish.tapeB)
    (center:Fin k→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L) :
    let gr:=texEpochRecordGuidePos hg
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let word:=fun w=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w)
    let pRead:=fun w l=>(word w l).1
    let pMarked:=fun w l=>(word w l).2
    let result:=run S before paid
    let datum:=fun i=>stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (before.tapeB (D0+Int.ofNat i))))))
    TexActualVirtualExitMaterial source m cursor D0 read marked child finish entry out rows →
    TexActualVirtualStationaryColumns L pRead pMarked
      (fun i=>before.tapeB (D+Int.ofNat i.val)) parentEntry entry →
    (∀ j,pMarked (before.tapeB (D+Int.ofNat (center j))) j=true) →
    (∀ j i,i<4*m+1→word (result.tapeB (D+Int.ofNat (center j-2*m+i))) j=E (datum i) j) →
    (∀ j z,D≤z → z≤D+Int.ofNat (4*L) → (∀ i<4*m+1,z≠D+Int.ofNat (center j-2*m+i))→
      word (result.tapeB z) j=word (before.tapeB z) j) →
    TexActualVirtualStationaryColumns L pRead pMarked
      (fun i=>result.tapeB (D+Int.ofNat i.val)) parentEntry out := by
  intro gr base U V read marked word pRead pMarked result datum exit prior centers copied untouched
  have childDatum:=texActualLateCodeThreeChildVirtualDatumMaterial hA hrA hb hp hd hh hr hg raw E
    source m cursor D0 child finish before entry out rows held exit
  obtain ⟨reports,actual,_,_,_⟩:=exit
  have centerEq (j:Fin k):texActualFixedRecordCoordinate parentEntry L (center j) j=entry.head j := by
    let i:Fin (4*L+1):=⟨center j,by have bound:=right j; omega⟩
    have mark:= (prior i j).2
    have trueMark:decide (texActualFixedRecordCoordinate parentEntry L (center j) j=entry.head j)=true :=
      mark.symm.trans (centers j)
    exact of_decide_eq_true trueMark
  let oldWord:=fun i j=>word (before.tapeB (D+Int.ofNat i)) j
  let newWord:=fun i j=>word (result.tapeB (D+Int.ofNat i)) j
  have priorPair (i:Nat) (hi:i≤4*L) (j:Fin k):oldWord i j=
      (entry.data j (texActualFixedRecordCoordinate parentEntry L i j),
        decide (texActualFixedRecordCoordinate parentEntry L i j=entry.head j)) := by
    have row:=prior ⟨i,by omega⟩ j
    exact Prod.ext row.1 row.2
  have copiedPair (j:Fin k) (i:Nat) (hi:i<4*m+1):newWord (center j-2*m+i) j=
      (out.data j (texActualFixedRecordCoordinate entry m i j),
        decide (texActualFixedRecordCoordinate entry m i j=out.head j)) :=
    (copied j i hi).trans (childDatum ⟨i,hi⟩ j)
  have untouchedPair (j:Fin k) (i:Nat) (hi:i≤4*L)
      (miss:∀ t<4*m+1,i≠center j-2*m+t):newWord i j=oldWord i j := by
    have nonneg:0≤Int.ofNat i:=Int.natCast_nonneg _
    have cast:Int.ofNat i≤Int.ofNat (4*L):=Int.ofNat_le.mpr hi
    have lower:D≤D+Int.ofNat i:=by omega
    have upper:D+Int.ofNat i≤D+Int.ofNat (4*L):=Int.add_le_add_left cast D
    have away:∀ t<4*m+1,D+Int.ofNat i≠D+Int.ofNat (center j-2*m+t):=by
      intro t ht eq
      exact miss t ht (Int.ofNat_inj.mp (Int.add_left_cancel eq))
    exact untouched j _ lower upper away
  have full:=texActualLateCodeThreeParentStationaryVirtualChartMaterial source L m cursor parentEntry entry out
    reports actual center left right centerEq oldWord newWord priorPair copiedPair untouchedPair
  intro i j
  have pair:=full i.val (Nat.le_of_lt_succ i.isLt) j
  exact ⟨congrArg Prod.fst pair,congrArg Prod.snd pair⟩

end TwoTapes.Physical.Preparation
