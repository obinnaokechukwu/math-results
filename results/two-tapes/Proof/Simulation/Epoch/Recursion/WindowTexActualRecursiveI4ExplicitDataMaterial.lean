module
public import WindowTexUnitSplitOriginalControl
public import WindowTexUnitOriginalPortTwoPaidTicks
public import WindowTexActualTreeEndpointMaterial
public import UpperPhysicalClockTreeActualFailureObservation
public import WindowTexActualVirtualExitRelationMaterial
public import WindowTexStationaryParentI1LiteralFirstDirectStage
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact prepared input to the actual fixed recursive simulator. The
stationary I1 is the native selected decoder on this physical
configuration. The independent original header and unit high
observations are those read at the actual entry. A strict recursive
call also carries the real physical ownership rectangles and the
contiguous source interval, not a new command stream. -/
def TexActualRecursiveFrameInputMaterial
    {q a b k g pa pb:Nat}
    (zero entry:Fin q)(high:Fin a→Bool)(token first last:Fin b→Bool)
    (U:UnaryCountCodec a b pa pb)(V:TexStationaryRecordView pb k g)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(epochStart row s K S:Nat)
    (A1 Bp:Int)(c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)(ordinal cursor:Nat)
    (ownsA ownsB writesA writesB:Int→Prop):Prop:=
  c.state=(if s=0 then zero else entry)∧
  TexStationaryParentI1 U V c A1 Bp s (2^s) logical.data logical.head ownsB∧
  (∀i<s,let w:=c.tapeB (Bp+Int.ofNat i);token w=true∧first w=decide (i=0)∧last w=decide (i+1=s))∧
  (s=0→token (c.tapeB Bp)=false∧high (c.tapeA A1)=true)∧
  cursor=epochStart+row*(2^s)∧cursor≤ordinal+1∧
  (∀i<2^s,∃cmd,source (cursor+i)=some cmd)∧
  (∀z,A1≤z→z<A1+Int.ofNat (K*2^s)→ ownsA z∧writesA z)∧
  (∀z,Bp≤z→z<Bp+Int.ofNat (S*2^s)→ ownsB z∧writesB z)

/-- The single strong-induction carrier for the actual same fixed P.
All output fields are properties of one reached physical run; the
relative tree is returned with this same Work and actual logical
transcript. The shared returned control is scoped by its literal
two homes, so descendant returns elsewhere are legal. The two
protected observers are chosen once from the actual carrier's
permanent fields; current logical cells are not frozen. -/
def TexActualRecursiveI4ReceiptMaterial
    {q u v a b k g:Nat}{OA OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (returned:Fin q)(read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (token first last:Fin b→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB)
    (epochStart price row s K S:Nat)(A1 Bp:Int)
    (c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)
    (ctrl:Fin v)(ordinal coin cursor:Nat)(latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB:Int→Prop):Prop:=
  let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
    (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
  let Report:=TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)
  let wrapAt:=fun (cfg:Configuration q a b)(virtual:Fin v)(ord co cur:Nat)
    (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))=>
    (⟨texTwoTapeOriginalConfig cfg (.working (.inl (cfg.state,virtual))) ord co,cur,lat⟩:State)
  let start:=wrapAt c ctrl ordinal coin cursor latch
  let D0:=Bp+Int.ofNat s
  let L:=2^s
  let headerObserve:=fun w:Option (TexTwoTapeOriginalWord a b)=>match w with
    | some (.inr y)=>some (token y,first y,last y)
    | _=>none
  ∃ (paid:Nat)(finish:Configuration q a b)(virt:Fin v)(ord co cur:Nat)
    (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))(rows:List Report)(out:TexActualVirtualRecordMaterial k g)(tree:ClockTree),
    0<paid∧finish.state=returned∧finish.headA=A1∧finish.headB=Bp∧
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (wrapAt finish virt ord co cur lat,rows)∧
    TexActualVirtualExitMaterial source L cursor D0 read marked c finish logical out rows∧
    cur=cursor+L∧ord=ordinal+L∧
    (∀t≤paid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      (ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
      A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
      Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (S*L))∧
    (∀t<paid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      ¬TexActualWrappedFrameAtReturned returned A1 Bp z)∧
    (∀t≤paid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      ∀i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (start.work.tape (1,Bp+Int.ofNat i)))∧
    (∀t≤paid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      ∀j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j)))∧
    (∀t≤paid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      ∀i≤4*L,stationaryB (z.work.tape (1,D0+Int.ofNat i))=stationaryB (start.work.tape (1,D0+Int.ofNat i)))∧
    (s=0→token (finish.tapeB Bp)=false∧paid=13)∧
    texActualTreeBegin tree=0∧texActualTreeStop tree=paid∧
    ClockTree.TexActualExponentCertificate source epochStart price s row tree

/-- The exact child evidence attached at the actual callback, before
choosing absolute dates. This remembers the actual returned
configuration and the original report list jointly with the same
physical child's relative tree. The frame fold later rebases this
tree to its real prePaid date. -/
def TexActualRelativeChildEvidenceMaterial {q u v a b k g:Nat}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (epochStart price exponent parentRow arityChild j paid:Nat)
    (finish:Configuration q a b)(rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))):Prop:=
  let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
    (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
  let wrapAt:=fun (c:Configuration q a b)(ctrl:Fin v)(ord co cur:Nat)
    (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))=>
    (⟨texTwoTapeOriginalConfig c (.working (.inl (c.state,ctrl))) ord co,cur,lat⟩:State)
  ∃ (child:Configuration q a b)(ctrl virt:Fin v)(ordinal coin cursor ord co cur:Nat)
    (latch lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical out:TexActualVirtualRecordMaterial k g)(tree:ClockTree),
    cursor=epochStart+(parentRow*arityChild+j)*2^exponent∧
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid (wrapAt child ctrl ordinal coin cursor latch)=
      some (wrapAt finish virt ord co cur lat,rows)∧
    TexActualVirtualExitMaterial source (2^exponent) cursor (child.headB+Int.ofNat exponent) read marked child finish logical out rows∧
    cur=cursor+2^exponent∧ord=ordinal+2^exponent∧
    texActualTreeBegin tree=0∧texActualTreeStop tree=paid∧
    ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*arityChild+j) tree

theorem texActualRelativeChildEvidenceMaterialTree {q u v a b k g:Nat}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (epochStart price exponent parentRow arityChild j paid:Nat)
    (finish:Configuration q a b)(rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (evidence:TexActualRelativeChildEvidenceMaterial P source coins read marked epochStart price exponent parentRow arityChild j paid finish rows):
    ∃ tree:ClockTree,texActualTreeBegin tree=0∧texActualTreeStop tree=paid∧
      ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*arityChild+j) tree:=by
  obtain ⟨_child,_ctrl,_virt,_ordinal,_coin,_cursor,_ord,_co,_cur,_latch,_lat,_logical,_out,tree,_source,_actual,_exit,_cursorExact,_ordinalExact,beginAt,stopAt,cert⟩:=evidence
  exact ⟨tree,beginAt,stopAt,cert⟩

end TwoTapes.Physical.Preparation
