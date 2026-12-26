module
public import WindowTexActualRootReturnedUVCloseColumnsMaterial
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexActualDetectorObservedFailureFromVirtualExit
public import WindowTexActualVirtualExitRelationMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedR6OuterRawDecodedPIdentityMaterial
public import WindowTexActualLateMovingFullHeaderWriterMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The chosen U/V frame decoder and actual moving detector readers are
the same raw logical record field on every physical selected word.
The same child exit and its actual event sequence are returned unchanged. -/
theorem texActualSelectedMovingChildExitRawColumnsMaterial {q A a b r p pa pb h k g:Nat}
    (hA:0<ConsumedPackedA a) (hrA:0<r) (hb:0<b) (hp:0<p)
    (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<h)
    (raw:UnaryCountCodec (ConsumedPackedA a) b pa pb) (E:Fin p≃(Fin k→Fin g×Bool))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (m cursor:Nat) (D0:Int)
    (child finish:Configuration q A (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (entry out:TexActualVirtualRecordMaterial k g)
    (rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) :
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let marked:=fun w j=>V.marked (U.keepB w) j
    TexActualVirtualExitMaterial source m cursor D0 read marked child finish entry out rows →
    TexActualVirtualExitMaterial source m cursor D0 (texActualDetectorWordData hp hd hh hr hg E)
      (texActualDetectorWordMark hp hd hh hr hg E) child finish entry out rows ∧
    (∀ i≤4*m,∀ j,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (finish.tapeB (D0+Int.ofNat i))) j=
      (out.data j (entry.head j+Int.ofNat i-Int.ofNat (2*m)),decide (entry.head j+Int.ofNat i-Int.ofNat (2*m)=out.head j))) :=by
  intro base U V read marked exit
  have dataEq:read=texActualDetectorWordData hp hd hh hr hg E:=by
    funext w j
    exact (texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E w j).1
  have markEq:marked=texActualDetectorWordMark hp hd hh hr hg E:=by
    funext w j
    exact (texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E w j).2.1
  refine ⟨?_,?_⟩
  · rw [←dataEq,←markEq]; exact exit
  · intro i hi j
    obtain ⟨reports,actual,events,inChart,outChart⟩:=exit
    have cell:=texActualRootReturnedUVCloseColumnsMaterial hA hrA hb hp hd hh hr hg raw E m D0 finish.tapeB entry out outChart i hi j
    have eq:entry.head j-2*Int.ofNat m+Int.ofNat i=entry.head j+Int.ofNat i-Int.ofNat (2*m):=by
      rw [show Int.ofNat (2*m)=2*Int.ofNat m from Int.natCast_mul _ _]
      omega
    rw [eq] at cell
    exact cell

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual strict child's returned header/readback on the same resumed
configuration. The native recursive header equality and real exit
supply every moving return header and raw logical column, not a
second virtual run or a future trace. -/
theorem texActualMovingReturnChildHeaderAndColumnsMaterial {q A a b r p pa pb h k g:Nat}
    (hA:0<ConsumedPackedA a) (hrA:0<r) (hb:0<b) (hp:0<p)
    (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<h)
    (raw:UnaryCountCodec (ConsumedPackedA a) b pa pb) (E:Fin p≃(Fin k→Fin g×Bool)) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (e cursor:Nat) (Bc:Int)
    (child resumed:Configuration q A (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (entry out:TexActualVirtualRecordMaterial k g)
    (rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) :
    let gr:=texEpochRecordGuidePos hg
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let marked:=fun w j=>V.marked (U.keepB w) j
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let H:=texActualLateMovingFullHeaderWriterMaterial hd hr gr
    (∀ i<e,let w:=child.tapeB (Bc+Int.ofNat i);token w=true∧first w=decide (i=0)∧last w=decide (i+1=e)) →
    (∀ i<e,let y:=resumed.tapeB (Bc+Int.ofNat i);let x:=child.tapeB (Bc+Int.ofNat i);
      (token y,first y,last y)=(token x,first x,last x)) →
    (e=0→token (resumed.tapeB Bc)=false) →
    TexActualVirtualExitMaterial source (2^e) cursor (Bc+Int.ofNat e) read marked child resumed entry out rows →
    ((∀ i<e,let w:=resumed.tapeB (Bc+Int.ofNat i);H.token w=true∧H.first w=decide (i=0)∧H.last w=decide (i+1=e)) ∧
      (e=0→H.token (resumed.tapeB Bc)=false)) ∧
    (∀ i≤4*2^e,∀ l,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (resumed.tapeB (Bc+Int.ofNat e+Int.ofNat i))) l=
      (out.data l (entry.head l+Int.ofNat i-Int.ofNat (2*2^e)),decide (entry.head l+Int.ofNat i-Int.ofNat (2*2^e)=out.head l))) ∧
    ∃ semanticRows:List (Fin k→Fin g),texActualVirtualRun source (2^e) cursor entry=some (out,semanticRows) ∧
      texActualExpectedEvents source cursor semanticRows=some (texActualPhysicalEventTrace rows) :=by
  intro gr base U V read marked token first last H header preserved zero exit
  have tokenEq:token=H.token:=texActualSelectedRawDecodedTokenFunctionMaterial hA hrA hb hp hd hr hg raw E hk
  have firstEq: first=H.first:=by
    funext w
    exact (texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E w ⟨0,hk⟩).2.2.2.1
  have lastEq: last=H.last:=by
    funext w
    exact (texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E w ⟨0,hk⟩).2.2.2.2
  have physical:=texActualSelectedMovingChildExitRawColumnsMaterial hA hrA hb hp hd hh hr hg raw E source (2^e) cursor
    (Bc+Int.ofNat e) child resumed entry out rows exit
  refine ⟨⟨?_,?_⟩,physical.2,?_⟩
  · intro i hi
    have h:=header i hi
    have eq:=preserved i hi
    have a:=congrArg Prod.fst eq
    have b:=congrArg (fun x=>x.2.1) eq
    have c:=congrArg (fun x=>x.2.2) eq
    rw [←tokenEq,←firstEq,←lastEq]
    exact ⟨a.trans h.1,b.trans h.2.1,c.trans h.2.2⟩
  · intro hz
    rw [←tokenEq]
    exact zero hz
  · obtain ⟨semanticRows,run,events,_in,_out⟩:=exit
    exact ⟨semanticRows,run,events⟩

end TwoTapes.Physical.Preparation
