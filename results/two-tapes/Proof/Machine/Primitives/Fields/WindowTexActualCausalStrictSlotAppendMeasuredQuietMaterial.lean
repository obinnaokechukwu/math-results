module
public import WindowTexActualCausalStrictSlotDatumMaterial
public import WindowTexActualRunWorkProperReturnAvoidanceMaterial
public import WindowTexActualVirtualEventChronologyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Extend one already earned strict-child edge by its genuinely
attained quiet continuation (e.g. actual fit failure/reanchor).
The added ticks belong to the SAME postPaid, not another child or
virtual interval; exact child tree, childRows and reports are
unchanged. Both physical fences and proper-address avoidance
follow from the actual adjacent measured Work. -/
theorem texActualCausalStrictSlotAppendMeasuredQuietMaterial
    {q u v a b k g:Nat}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool)
    (epochStart price exponent row slots j quietPaid:Nat)
    (x y z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (logical out:TexActualVirtualRecordMaterial k g)
    (d:TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g))
    (quietRows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (fence proper:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))→Prop) :
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let n:=d.prePaid+2+d.postPaid+d.childPaid
    let extended:TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g):=
      ⟨d.prePaid,d.childPaid,d.postPaid+quietPaid,d.rows++quietRows,d.reports,d.tree⟩
    Work n x=some (y,d.rows) →
    Work quietPaid y=some (z,quietRows) →
    texActualPhysicalEventTrace quietRows=[] →
    texActualVirtualRun source (2^exponent) x.cursor logical=some (out,d.reports) →
    texActualExpectedEvents source x.cursor d.reports=some (texActualPhysicalEventTrace d.rows) →
    TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price exponent row slots j
      (x,logical) (y,out) d →
    (∀t≤n,∀ w rs,Work t x=some (w,rs)→fence w) →
    (∀t≤quietPaid,∀ w rs,Work t y=some (w,rs)→fence w) →
    (∀t<n,∀ w rs,Work t x=some (w,rs)→¬proper w) →
    (∀t<quietPaid,∀ w rs,Work t y=some (w,rs)→¬proper w) →
    Work (extended.prePaid+2+extended.postPaid+extended.childPaid) x=some (z,extended.rows) ∧
    texActualVirtualRun source (2^exponent) x.cursor logical=some (out,extended.reports) ∧
    texActualExpectedEvents source x.cursor extended.reports=some (texActualPhysicalEventTrace extended.rows) ∧
    TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price exponent row slots j
      (x,logical) (z,out) extended ∧
    (∀t≤extended.prePaid+2+extended.postPaid+extended.childPaid,∀ w rs,Work t x=some (w,rs)→fence w) ∧
    (∀t<extended.prePaid+2+extended.postPaid+extended.childPaid,∀ w rs,Work t x=some (w,rs)→¬proper w) :=by
  intro Work n extended oldWork quietWork quietTrace virtual events childEvidence oldFence quietFence oldProper quietProper
  have joined:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins n quietPaid x y z d.rows quietRows
    fence oldWork quietWork oldFence quietFence
  have properJoined:=texActualRunWorkJoinProperAvoidanceMaterial (originalPaperPreDriver P) source coins n quietPaid x y z d.rows quietRows
    proper oldWork quietWork oldProper quietProper
  have clock:extended.prePaid+2+extended.postPaid+extended.childPaid=n+quietPaid:=by
    change d.prePaid+2+(d.postPaid+quietPaid)+d.childPaid=d.prePaid+2+d.postPaid+d.childPaid+quietPaid
    omega
  have newEvents:texActualExpectedEvents source x.cursor extended.reports=some (texActualPhysicalEventTrace extended.rows):=by
    change texActualExpectedEvents source x.cursor d.reports=some (texActualPhysicalEventTrace (d.rows++quietRows))
    rw [texActualPhysicalEventTraceAppend,quietTrace,List.append_nil]
    exact events
  obtain ⟨child,childFinish,afterChild,ctrl,virt,ord,co,cur,ord',co',cur',lat,lat',preRows,childRows,callerRows,postRows,
    pre,childWork,caller,post,rowsEq,sourceAt,childExit,curEq,ordEq,treeBegin,treeStop,cert⟩:=childEvidence
  let resumed:=texActualNonrootPhysicalWrap (u:=u) afterChild virt ord' co' cur' lat'
  have newPost:Work (d.postPaid+quietPaid) resumed=some (z,postRows++quietRows):=
    texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins d.postPaid quietPaid resumed y z postRows quietRows post quietWork
  have newRows:extended.rows=(preRows++(childRows++callerRows))++(postRows++quietRows):=by
    change d.rows++quietRows=(preRows++(childRows++callerRows))++(postRows++quietRows)
    rw [rowsEq,List.append_assoc]
  have evidence:TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price exponent row slots j
      (x,logical) (z,out) extended:=
    ⟨child,childFinish,afterChild,ctrl,virt,ord,co,cur,ord',co',cur',lat,lat',preRows,childRows,callerRows,postRows++quietRows,
      pre,childWork,caller,newPost,newRows,sourceAt,childExit,curEq,ordEq,treeBegin,treeStop,cert⟩
  rw [clock]
  exact ⟨joined.1,virtual,newEvents,evidence,joined.2,properJoined⟩

end TwoTapes.Physical.Preparation
