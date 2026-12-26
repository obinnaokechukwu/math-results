module
public import WindowTexActualMovingCausalPrefixPacketMaterial
public import WindowTexActualCausalParentPhysicalQuietPatchMaterial
public import WindowTexActualRunWorkProperReturnAvoidanceMaterial
public import WindowTexActualVirtualEventChronologyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One attained moving prefix through its actual child/caller/code2
return, followed by the actual measured quiet detector/shift/post tail.
Its exact same child tree, semantic replies and physical report lists
give the causal parent edge, with the final stationary observer and
proper-address fence also retained. No second child or future path. -/
theorem texActualMovingCausalPhysicalEdgeFromPrefixAndQuietTailMaterial {q u v A B k g:Nat}{OA C V OB:Type}
    (S:Table q A B)
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord A B) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart price parentRow slots j e K SB:Nat) (Aj W Bc:Int)
    (read:Fin B→Fin k→Fin g) (marked:Fin B→Fin k→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord A B)→OA)
    (preObserver:Fin A→C) (returnObserver:Fin A→V)
    (ownsA ownsB:Int→Prop)
    (x:Configuration q A B) (ctrl:Fin v) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical:TexActualVirtualRecordMaterial k g)
    (pack:TexActualMovingCausalPrefixPacketMaterial S P source coins epochStart price parentRow slots j e K SB Aj W Bc
      read marked permanentA preObserver returnObserver ownsA ownsB x ctrl ordinal coin cursor latch logical)
    (z:Configuration q A B) (tailPaid:Nat)
    (tailRows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (stationaryB:Option (TexTwoTapeOriginalWord A B)→OB) (D0:Int) (L:Nat)
    (fence proper:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g))→Prop):
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let start:=texActualNonrootPhysicalWrap (u:=u) x ctrl ordinal coin cursor latch
    let child:=texActualNonrootPhysicalWrap (u:=u) pack.child ctrl ordinal coin cursor latch
    let resumed:=texActualNonrootPhysicalWrap (u:=u) pack.resumed pack.virt pack.ord pack.co pack.cur pack.lat
    let returned:=texActualNonrootPhysicalWrap (u:=u) pack.out pack.virt pack.ord pack.co pack.cur pack.lat
    let y:=texActualNonrootPhysicalWrap (u:=u) z pack.virt pack.ord pack.co pack.cur pack.lat
    cursor=epochStart+(parentRow*slots+j)*2^e →
    Work tailPaid returned=some (y,tailRows) →
    texActualPhysicalEventTrace tailRows=[] →
    (∀ t≤pack.prePaid,∀ w rs,Work t start=some (w,rs)→fence w) →
    (∀ t≤pack.childPaid+2,∀ w rs,Work t child=some (w,rs)→fence w) →
    (∀ t≤pack.returnPaid,∀ w rs,Work t resumed=some (w,rs)→fence w) →
    (∀ t≤tailPaid,∀ w rs,Work t returned=some (w,rs)→fence w) →
    (∀ t<pack.prePaid,∀ w rs,Work t start=some (w,rs)→ ¬proper w) →
    (∀ t<pack.childPaid+2,∀ w rs,Work t child=some (w,rs)→ ¬proper w) →
    (∀ t<pack.returnPaid,∀ w rs,Work t resumed=some (w,rs)→ ¬proper w) →
    (∀ t<tailPaid,∀ w rs,Work t returned=some (w,rs)→ ¬proper w) →
    (∀ i≤4*L,stationaryB (y.work.tape (1,D0+Int.ofNat i))=stationaryB (start.work.tape (1,D0+Int.ofNat i))) →
    ∃ d:TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g),
      TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB D0 L fence proper read marked epochStart price e parentRow slots j
        (start,logical) (y,pack.logicalOut) d ∧
      d.prePaid=pack.prePaid ∧ d.childPaid=pack.childPaid ∧ d.postPaid=pack.returnPaid+tailPaid ∧
      d.tree=pack.tree ∧ d.reports=pack.semanticRows :=by
  intro Work start child resumed returned y sourceAt tailWork tailQuiet preFence strictFence returnFence tailFence
    preAvoid strictAvoid returnAvoid tailAvoid station
  let preRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) (run S x) cursor ordinal 0 pack.prePaid
  let callerRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) (run S pack.finish) pack.cur pack.ord 0 2
  let returnRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) (run S pack.resumed) pack.cur pack.ord 0 pack.returnPaid
  let strictRows:=pack.rows++callerRows
  let postRows:=returnRows++tailRows
  have pre:Work pack.prePaid start=some (child,preRows):=by
    have h:=pack.preWork pack.prePaid le_rfl
    rw [←pack.childEq] at h
    exact h
  have strictWork:Work (pack.childPaid+2) child=some (resumed,strictRows):=by
    have h:=pack.callerCombined 2 le_rfl
    rw [←pack.resumedEq] at h
    exact h
  have returnedWork:Work pack.returnPaid resumed=some (returned,returnRows):=by
    have h:=pack.returnWork pack.returnPaid le_rfl
    rw [←pack.outEq] at h
    exact h
  obtain ⟨headWork,headFence⟩:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins
    pack.prePaid (pack.childPaid+2) start child resumed preRows strictRows fence pre strictWork preFence strictFence
  obtain ⟨postWork,postFence⟩:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins
    pack.returnPaid tailPaid resumed returned y returnRows tailRows fence returnedWork tailWork returnFence tailFence
  obtain ⟨whole,allFence⟩:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins
    (pack.prePaid+(pack.childPaid+2)) (pack.returnPaid+tailPaid) start resumed y (preRows++strictRows) postRows fence headWork postWork headFence postFence
  have headAvoid:=texActualRunWorkJoinProperAvoidanceMaterial (originalPaperPreDriver P) source coins
    pack.prePaid (pack.childPaid+2) start child resumed preRows strictRows proper pre strictWork preAvoid strictAvoid
  have postAvoid:=texActualRunWorkJoinProperAvoidanceMaterial (originalPaperPreDriver P) source coins
    pack.returnPaid tailPaid resumed returned y returnRows tailRows proper returnedWork tailWork returnAvoid tailAvoid
  have avoid:=texActualRunWorkJoinProperAvoidanceMaterial (originalPaperPreDriver P) source coins
    (pack.prePaid+(pack.childPaid+2)) (pack.returnPaid+tailPaid) start resumed y (preRows++strictRows) postRows proper headWork postWork headAvoid postAvoid
  have clock:pack.prePaid+(pack.childPaid+2)+(pack.returnPaid+tailPaid)=pack.prePaid+2+(pack.returnPaid+tailPaid)+pack.childPaid:=by omega
  rw [clock] at whole allFence avoid
  obtain ⟨replies,virtual,events,_,_⟩:=pack.strictExit
  have sameReplies:replies=pack.semanticRows:=congrArg Prod.snd (Option.some.inj (virtual.symm.trans pack.actual))
  rw [sameReplies] at events
  have preQuiet:texActualPhysicalEventTrace preRows=[]:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) (run S x) cursor ordinal 0 pack.prePaid
  have returnQuiet:texActualPhysicalEventTrace returnRows=[]:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) (run S pack.resumed) pack.cur pack.ord 0 pack.returnPaid
  have postQuiet:texActualPhysicalEventTrace postRows=[]:=by
    unfold postRows
    rw [texActualPhysicalEventTraceAppend,returnQuiet,tailQuiet,List.nil_append]
  have concat:texActualPhysicalEventTrace ((preRows++strictRows)++postRows)=texActualPhysicalEventTrace strictRows:=by
    rw [texActualPhysicalEventTraceAppend,texActualPhysicalEventTraceAppend,preQuiet,postQuiet,List.nil_append,List.append_nil]
  have expected:texActualExpectedEvents source cursor pack.semanticRows=some (texActualPhysicalEventTrace ((preRows++strictRows)++postRows)):=by
    rw [concat]
    exact events
  let d:TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g):=
    ⟨pack.prePaid,pack.childPaid,pack.returnPaid+tailPaid,(preRows++strictRows)++postRows,pack.semanticRows,pack.tree⟩
  have childExit:TexActualVirtualExitMaterial source (2^e) cursor (pack.child.headB+Int.ofNat e) read marked pack.child pack.finish logical pack.logicalOut pack.rows:=by
    rw [pack.childB]
    exact pack.childExit
  have childEvidence:TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price e parentRow slots j (start,logical) (y,pack.logicalOut) d:=
    ⟨pack.child,pack.finish,pack.resumed,ctrl,pack.virt,ordinal,coin,cursor,pack.ord,pack.co,pack.cur,latch,pack.lat,preRows,pack.rows,callerRows,postRows,
      pre,pack.strictWork,pack.callerWork,postWork,rfl,sourceAt,childExit,pack.curEq,pack.ordEq,pack.treeBegin,pack.treeStop,pack.treeCert⟩
  refine ⟨d,⟨whole,pack.actual,expected,allFence,childEvidence,avoid,station⟩,rfl,rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
