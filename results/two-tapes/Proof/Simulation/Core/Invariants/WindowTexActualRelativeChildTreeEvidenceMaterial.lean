module
public import WindowTexActualRecursiveI4ExplicitDataMaterial
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact strict-child evidence with the actual selected relative tree exposed.
This is the original real Work/source/virtual receipt, not an independently
chosen child tree. -/
def TexActualRelativeChildTreeEvidenceMaterial {q u v a b k g:Nat}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (epochStart price exponent parentRow arityChild j paid:Nat)
    (tree:ClockTree)(finish:Configuration q a b)(rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))):Prop:=
  let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
    (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
  let wrapAt:=fun (c:Configuration q a b)(ctrl:Fin v)(ord co cur:Nat)
    (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))=>
    (⟨texTwoTapeOriginalConfig c (.working (.inl (c.state,ctrl))) ord co,cur,lat⟩:State)
  ∃ (child:Configuration q a b)(ctrl virt:Fin v)(ordinal coin cursor ord co cur:Nat)
    (latch lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical out:TexActualVirtualRecordMaterial k g),
    cursor=epochStart+(parentRow*arityChild+j)*2^exponent∧
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid (wrapAt child ctrl ordinal coin cursor latch)=
      some (wrapAt finish virt ord co cur lat,rows)∧
    TexActualVirtualExitMaterial source (2^exponent) cursor (child.headB+Int.ofNat exponent) read marked child finish logical out rows∧
    cur=cursor+2^exponent∧ord=ordinal+2^exponent∧
    texActualTreeBegin tree=0∧texActualTreeStop tree=paid∧
    ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*arityChild+j) tree

theorem texActualRelativeChildTreeEvidenceMaterialTree {q u v a b k g:Nat}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (epochStart price exponent parentRow arityChild j paid:Nat)
    (tree:ClockTree)(finish:Configuration q a b)(rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (evidence:TexActualRelativeChildTreeEvidenceMaterial P source coins read marked epochStart price exponent parentRow arityChild j paid tree finish rows):
    texActualTreeBegin tree=0∧texActualTreeStop tree=paid∧
      ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*arityChild+j) tree:=by
  obtain ⟨_child,_ctrl,_virt,_ordinal,_coin,_cursor,_ord,_co,_cur,_latch,_lat,_logical,_out,_source,_actual,_exit,_cursorExact,_ordinalExact,beginAt,stopAt,cert⟩:=evidence
  exact ⟨beginAt,stopAt,cert⟩

end TwoTapes.Physical.Preparation
