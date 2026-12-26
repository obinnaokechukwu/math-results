module
public import WindowTexActualOuterPreparedUnitReaderFieldsMaterial
public import WindowTexActualOuterASelectedCountCodecMaterial
public import WindowTexActualVirtualUnitCoordinateChartMaterial
public import WindowTexOriginalWindowCopybackActualLaneFields
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedFrameI1RawColumnsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual selected late direct pre-stage copies exactly the
child interval around each current true parent lane center. The
native selected child reader factors through that literal copied
record. From the true prior parent stationary chart, derive the
actual strict child's entry-centered virtual chart (same original
logical entry, not a new arbitrary child input). -/
theorem texActualLateChildEntranceVirtualChartMaterial {Q a b r p pa pb h k g:Nat}
    (hA:0<ConsumedPackedA a) (hrA:0<r) (hb:0<b) (hp:0<p)
    (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<h)
    (raw:UnaryCountCodec (ConsumedPackedA a) b pa pb) (E:Fin p≃(Fin k→Fin g×Bool))
    (L m:Nat) (D Dchild:Int)
    (parent child:Configuration Q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (parentEntry entry:TexActualVirtualRecordMaterial k g)
    (center:Fin k→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (centerEq:∀ j,texActualFixedRecordCoordinate parentEntry L (center j) j=entry.head j) :
    let gr:=texEpochRecordGuidePos hg
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let word:=fun w=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w)
    TexActualVirtualStationaryColumns L (fun w l=>(word w l).1) (fun w l=>(word w l).2)
      (fun i=>parent.tapeB (D+Int.ofNat i.val)) parentEntry entry →
    (∀ j i,i≤4*m → E (stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (child.tapeB (Dchild+Int.ofNat i)))))) j=
      word (parent.tapeB (D+Int.ofNat (center j-2*m+i))) j) →
    TexActualVirtualStationaryColumns m read marked
      (fun i=>child.tapeB (Dchild+Int.ofNat i.val)) entry entry := by
  intro gr base U V read marked word chart copied i j
  have hi:i.val≤4*m:=Nat.le_of_lt_succ i.isLt
  let column:=center j-2*m+i.val
  have within:column≤4*L:=by
    dsimp [column]
    have l:=left j
    have rj:=right j
    omega
  let cidx:Fin (4*L+1):=⟨column,by omega⟩
  have coord:texActualFixedRecordCoordinate parentEntry L column j=
      texActualFixedRecordCoordinate entry m i.val j := by
    have balance:column+2*m=center j+i.val:=by dsimp [column]; have :=left j; omega
    have cast:Int.ofNat column+Int.ofNat (2*m)=Int.ofNat (center j)+Int.ofNat i.val:=calc
      _=Int.ofNat (column+2*m):=Int.ofNat_add_ofNat _ _
      _=Int.ofNat (center j+i.val):=congrArg Int.ofNat balance
      _=_:=(Int.ofNat_add_ofNat _ _).symm
    have atCenter:entry.head j=parentEntry.head j+Int.ofNat (center j)-Int.ofNat (2*L):=(centerEq j).symm
    unfold texActualFixedRecordCoordinate
    rw [atCenter]
    omega
  let w:=child.tapeB (Dchild+Int.ofNat i.val)
  let data:=stationaryTaggedSlotData hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr w)))
  have fields:=texActualOuterPreparedUnitReaderFieldsMaterial hA hrA hb hp hd hr hg raw E w j
  have readEq:read w j=(E data j).1:=fields.1
  have markedEq:marked w j=(E data j).2:=fields.2.1
  have transfer:E data j=word (parent.tapeB (D+Int.ofNat column)) j:=copied j i.val hi
  have oldRow:=chart cidx j
  have oldRead:(word (parent.tapeB (D+Int.ofNat column)) j).1=
      entry.data j (texActualFixedRecordCoordinate parentEntry L column j):=oldRow.1
  have oldMark:(word (parent.tapeB (D+Int.ofNat column)) j).2=
      decide (texActualFixedRecordCoordinate parentEntry L column j=entry.head j):=oldRow.2
  rw [coord] at oldRead oldMark
  exact ⟨readEq.trans ((congrArg Prod.fst transfer).trans oldRead),
    markedEq.trans ((congrArg Prod.snd transfer).trans oldMark)⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual copied columns recovered from the same measured child and
the attained prior parent chart. This is the exact raw-column input
for strict recursive I1, not a separately selected logical record. -/
theorem texActualLateChildEntranceRawColumnsMaterial {Q a b r p pa pb h k g:Nat}
    (hA:0<ConsumedPackedA a) (hrA:0<r) (hb:0<b) (hp:0<p)
    (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<h)
    (raw:UnaryCountCodec (ConsumedPackedA a) b pa pb) (E:Fin p≃(Fin k→Fin g×Bool))
    (L m:Nat) (D Dchild:Int)
    (parent child:Configuration Q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (parentEntry entry:TexActualVirtualRecordMaterial k g)
    (center:Fin k→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (centerEq:∀ j,texActualFixedRecordCoordinate parentEntry L (center j) j=entry.head j) :
    let gr:=texEpochRecordGuidePos hg
    let _base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let _U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec _base hg)
    let _V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let word:=fun w=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w)
    TexActualVirtualStationaryColumns L (fun w l=>(word w l).1) (fun w l=>(word w l).2)
      (fun i=>parent.tapeB (D+Int.ofNat i.val)) parentEntry entry →
    (∀ j i,i≤4*m → E (stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (child.tapeB (Dchild+Int.ofNat i)))))) j=
      word (parent.tapeB (D+Int.ofNat (center j-2*m+i))) j) →
    ∀ i<4*m+1,∀ j:Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg E (child.tapeB (Dchild+Int.ofNat i)) j=
        (entry.data j (entry.head j+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m)) := by
  intro gr base U V word chart copied i hi j
  let idx:Fin (4*m+1):=⟨i,hi⟩
  have actual:=texActualLateChildEntranceVirtualChartMaterial hA hrA hb hp hd hh hr hg raw E
    L m D Dchild parent child parentEntry entry center left right centerEq chart copied
  let read:=fun w l=>V.symbol (U.keepB w) l
  let marked:=fun w l=>V.marked (U.keepB w) l
  let w:=child.tapeB (Dchild+Int.ofNat i)
  have rawFields:=texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E w j
  have row:read w j=entry.data j (texActualFixedRecordCoordinate entry m i j) := (actual idx j).1
  have mark:marked w j=decide (i=2*m) :=
    texActualVirtualStationaryEntryMark m read marked (fun ii=>child.tapeB (Dchild+Int.ofNat ii.val))
      entry actual idx j
  exact Prod.ext (rawFields.1.symm.trans row) (rawFields.2.1.symm.trans mark)

end TwoTapes.Physical.Preparation
