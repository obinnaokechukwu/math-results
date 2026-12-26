module
public import WindowTexActualTotalBinaryStoreReportIntervalMaterial
public import WindowTexActualTotalBinaryStorePhysicalReplayOneMaterial
public import TrailingInputReportClock
import Lean.Elab.Tactic.Omega
public import WindowTexActualEpochWorkFirstReplyCut

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- Replay every actual raw tick. The only report sequence premise is
the actual measured reference transcript. Its first element forces
each observed scan; the linked physical store prints only the actual
held answer of the corresponding stage. No other tape execution. -/
theorem texActualTotalStorePhysicalReplayWorkMaterial {p k:Nat}{Q Sym:Type}
    (program:OriginalPaperPreWorkProgram p k Q Sym (Fin 3))(blank:Fin 3)
    (commands:Nat→StoreTuple k)(report:Nat→Fin k→Fin 3)(coins:CoinTable)
    (deterministic:∀ q xs,program.asks q xs=false)
    (paid count:Nat)
    {raw rawFinish:TexActualTotalStoreRawStateMaterial p k Q Sym}
    {store:TexActualTotalStorePhysicalStateMaterial p k Q Sym}
    {rows:List (TrailingReport p (OriginalPaperParallelAction k (Fin 3)) (Fin k→Fin 3))}
    (link:TexActualTotalStorePhysicalLinkMaterial blank commands report raw store)
    (actual:texUnitOriginalRunWork (originalPaperPreDriver program)
      (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins paid raw=some (rawFinish,rows))
    (reports:rows.filterMap TrailingReport.reply=
      texActualTotalStoreReportIntervalMaterial report count raw.work.header.ordinal):
    ∃ storeFinish out outCount,
      texUnitOriginalRunWork (texActualTotalStorePhysicalPortMaterial program blank)
        (fun n=>some (commands n)) coins paid store=some (storeFinish,out) ∧
      TexActualTotalStorePhysicalLinkMaterial blank commands report rawFinish storeFinish ∧
      storeFinish.work.header.ordinal=store.work.header.ordinal+outCount ∧
      out.filterMap TrailingReport.reply=
        texActualTotalStoreReportIntervalMaterial
          (fun n=>texActualTotalStoreReplyMaterial blank (commands n) (report (2*n))) outCount store.work.header.ordinal := by
  induction paid generalizing count raw store rawFinish rows with
  | zero=>
    change some (raw,[])=some (rawFinish,rows) at actual
    cases Option.some.inj actual
    exact ⟨store,[],0,rfl,link,by simp,rfl⟩
  | succ paid ih=>
    cases step:trailingStep (originalPaperPreDriver program)
      (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins raw with
    | none=>simp [texUnitOriginalRunWork,step] at actual
    | some pair=>
      obtain ⟨rawNext,row⟩:=pair
      cases tail:texUnitOriginalRunWork (originalPaperPreDriver program)
        (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins paid rawNext with
      | none=>simp [texUnitOriginalRunWork,step,tail] at actual
      | some pair=>
        obtain ⟨done,rest⟩:=pair
        have eq:(done,row::rest)=(rawFinish,rows):=by
          apply Option.some.inj
          simpa [texUnitOriginalRunWork,step,tail] using actual
        cases eq
        have rawClock:=trailing_step_preserves_report_clock
          (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins step
        have split:
            (∀ seen,row.reply=some seen→seen=report raw.work.header.ordinal) ∧
            ∃ remaining,rest.filterMap TrailingReport.reply=
              texActualTotalStoreReportIntervalMaterial report remaining rawNext.work.header.ordinal := by
          cases seenEq:row.reply with
          | none=>
            refine ⟨?_,count,?_⟩
            · intro x impossible
              contradiction
            · have ord:rawNext.work.header.ordinal=raw.work.header.ordinal:=by
                simpa [seenEq] using rawClock.2.2.1
              rw [ord]
              simpa [List.filterMap_cons,seenEq] using reports
          | some seen=>
            cases count with
            | zero=>simp [seenEq,texActualTotalStoreReportIntervalMaterial] at reports
            | succ remaining=>
              have cells:seen::rest.filterMap TrailingReport.reply=
                  report raw.work.header.ordinal::
                    texActualTotalStoreReportIntervalMaterial report remaining (raw.work.header.ordinal+1):=by
                simpa [List.filterMap_cons,seenEq,texActualTotalStoreReportIntervalMaterial] using reports
              have ord:rawNext.work.header.ordinal=raw.work.header.ordinal+1:=by
                simpa [seenEq] using rawClock.2.2.1
              refine ⟨?_,remaining,?_⟩
              · intro x xEq
                exact (Option.some.inj xEq).symm.trans (List.cons.inj cells).1
              · rw [ord]
                exact (List.cons.inj cells).2
        obtain ⟨remaining,remainingReports⟩:=split.2
        obtain ⟨storeNext,rowOut,storeStep,nextLink,answer⟩:=
          texActualTotalStorePhysicalReplayOneMaterial program blank commands report coins deterministic link step split.1
        obtain ⟨storeFinish,out,outCount,storeTail,endLink,endOrd,endReports⟩:=
          ih remaining nextLink tail remainingReports
        have storeClock:=trailing_step_preserves_report_clock
          (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins storeStep
        have full:texUnitOriginalRunWork (texActualTotalStorePhysicalPortMaterial program blank)
            (fun n=>some (commands n)) coins (paid+1) store=some (storeFinish,rowOut::out):=by
          simp [texUnitOriginalRunWork,storeStep,storeTail]
        cases printed:rowOut.reply with
        | none=>
          have ord:storeNext.work.header.ordinal=store.work.header.ordinal:=by
            simpa [printed] using storeClock.2.2.1
          refine ⟨storeFinish,rowOut::out,outCount,full,endLink,?_,?_⟩
          · exact endOrd.trans (congrArg (fun z=>z+outCount) ord)
          · rw [ord] at endReports
            simpa [List.filterMap_cons,printed] using endReports
        | some bit=>
          have ord:storeNext.work.header.ordinal=store.work.header.ordinal+1:=by
            simpa [printed] using storeClock.2.2.1
          refine ⟨storeFinish,rowOut::out,outCount+1,full,endLink,?_,?_⟩
          · rw [endOrd,ord]
            omega
          · rw [ord] at endReports
            simp only [List.filterMap_cons,printed,texActualTotalStoreReportIntervalMaterial]
            rw [answer bit printed,endReports]

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

theorem texActualTotalStoreReportIntervalLengthMaterial {V:Type}(report:Nat→V)(n start:Nat):
    (texActualTotalStoreReportIntervalMaterial report n start).length=n := by
  induction n generalizing start with
  | zero=>rfl
  | succ n ih=>simp [texActualTotalStoreReportIntervalMaterial,ih]

/-- The count of genuine emitted replies on the actual first-cut
transcript is the exact ordinal gain, including all silent ticks. -/
theorem texActualTotalStoreFirstCutCountMaterial {p:Nat}{Q Cmd Sym Reply:Type}
    (M:TrailingMachine p Q Cmd Sym Reply)(source:CommandSchedule Cmd)(coins:CoinTable)
    (cut fuel:Nat){start finish:TrailingState p Q Sym Cmd}{rows:List (TrailingReport p Cmd Reply)}
    (actual:runTrailingToReply M source coins cut fuel start=some (finish,rows)):
    start.work.header.ordinal+(rows.filterMap TrailingReport.reply).length=finish.work.header.ordinal := by
  induction fuel generalizing start finish rows with
  | zero=>
    by_cases atCut:start.work.header.ordinal=cut
    · have e:some (start,[])=some (finish,rows):=by simpa [runTrailingToReply,atCut] using actual
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj e)
      simp
    · simp [runTrailingToReply,atCut] at actual
  | succ fuel ih=>
    by_cases atCut:start.work.header.ordinal=cut
    · have e:some (start,[])=some (finish,rows):=by simpa [runTrailingToReply,atCut] using actual
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj e)
      simp
    · by_cases beforeCut:start.work.header.ordinal<cut
      · cases step:trailingStep M source coins start with
        | none=>simp [runTrailingToReply,atCut,beforeCut,step] at actual
        | some pair=>
          obtain ⟨next,row⟩:=pair
          cases tail:runTrailingToReply M source coins cut fuel next with
          | none=>simp [runTrailingToReply,atCut,beforeCut,step,tail] at actual
          | some pair=>
            obtain ⟨done,rest⟩:=pair
            have e:some (done,row::rest)=some (finish,rows):=by
              simpa [runTrailingToReply,atCut,beforeCut,step,tail] using actual
            obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj e)
            have h:=ih tail
            have ord:next.work.header.ordinal=start.work.header.ordinal+
                (if row.reply.isSome then 1 else 0):=
              (trailing_step_preserves_report_clock M source coins step).2.2.1
            rw [ord] at h
            cases printed:row.reply with
            | none=>simp_all
            | some _=>simp_all; omega
      · simp [runTrailingToReply,atCut,beforeCut] at actual

theorem texActualTotalStoreLinkedReadyMaterial {p k:Nat}{Q Sym:Type}
    {blank:Fin 3}{commands:Nat→StoreTuple k}{report:Nat→Fin k→Fin 3}
    {raw:TexActualTotalStoreRawStateMaterial p k Q Sym}
    {store:TexActualTotalStorePhysicalStateMaterial p k Q Sym}
    (link:TexActualTotalStorePhysicalLinkMaterial blank commands report raw store)
    (n:Nat)(ready:∃ q,raw.work.header.control=.inputReady q)
    (cursor:raw.cursor=2*n)(_ordinal:raw.work.header.ordinal=2*n+1):
    store.cursor=n ∧ store.work.header.ordinal=n := by
  cases link with
  | boot=>obtain ⟨_,h⟩:=ready; cases h
  | first=>obtain ⟨_,h⟩:=ready; cases h
  | second=>obtain ⟨_,h⟩:=ready; cases h
  | ready m q heads tape rl sl=>
    change 2*m=2*n at cursor
    change m=n ∧ m=n
    have eq:m=n:=by omega
    exact ⟨eq,eq⟩
  | secondReady m q heads tape rl sl=>
    change 2*m+1=2*n at cursor
    omega

/-- A measured raw run through its terminal pre-report supplies a
genuine bounded first store reply cut, with exactly the total command
word's answers and no consultation beyond that requested prefix. -/
theorem texActualTotalStorePhysicalCutMaterial {p k:Nat}{Q Sym:Type}
    (program:OriginalPaperPreWorkProgram p k Q Sym (Fin 3))(blank:Fin 3)
    (commands:Nat→StoreTuple k)(coins:CoinTable)(deterministic:∀ q xs,program.asks q xs=false)
    (q:Q)(heads:Fin p→Int)(tape:TapeView p Sym)(n paid:Nat)
    {rawFinish:TexActualTotalStoreRawStateMaterial p k Q Sym}
    {rows:List (TrailingReport p (OriginalPaperParallelAction k (Fin 3)) (Fin k→Fin 3))}
    (actual:texUnitOriginalRunWork (originalPaperPreDriver program)
      (texActualTotalStoreCompiledSourceMaterial blank commands) coins paid
      (texActualTotalStoreRawCfgMaterial (.working q) heads tape 0 0 none)=some (rawFinish,rows))
    (reports:rows.filterMap TrailingReport.reply=texActualTotalStoreReportsMaterial blank commands n++
      [texActualVirtualPreReport (texActualTotalStoreStageMaterial blank commands n)])
    (ready:∃ mode,rawFinish.work.header.control=.inputReady mode)
    (cursor:rawFinish.cursor=2*n)(ordinal:rawFinish.work.header.ordinal=2*n+1):
    let M:=texActualTotalStorePhysicalPortMaterial program blank
    let start:=texActualTotalStorePhysicalCfgMaterial (.boot q) heads tape 0 none
    ∃ finish out,runTrailingToReply M (fun i=>some (commands i)) coins n paid start=some (finish,out) ∧
      out.filterMap TrailingReport.reply=
        texActualTotalStoreReportIntervalMaterial
          (fun i j=>originalVirtualStoreLogicalReply (commands i j) (texActualTotalStoreLogicalStageMaterial commands i j)) n 0 ∧
      (∀ row∈out,∀ seen,row.consulted=some seen→seen.position<n) := by
  intro M start
  let report:=texActualTotalStoreExpectedReportMaterial blank commands
  have feedback:texActualTotalStoreFeedbackSourceMaterial blank commands report=
      texActualTotalStoreCompiledSourceMaterial blank commands:=texActualTotalStoreExpectedFeedbackMaterial blank commands
  have path:texUnitOriginalRunWork (originalPaperPreDriver program)
      (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins paid
      (texActualTotalStoreRawCfgMaterial (.working q) heads tape 0 0 none)=some (rawFinish,rows):=by
    rw [feedback]
    exact actual
  have interval:rows.filterMap TrailingReport.reply=texActualTotalStoreReportIntervalMaterial report (2*n+1) 0:=
    reports.trans (texActualTotalStoreWordTerminalReportIntervalMaterial blank commands n)
  have link:TexActualTotalStorePhysicalLinkMaterial blank commands report
      (texActualTotalStoreRawCfgMaterial (.working q) heads tape 0 0 none) start:=
    TexActualTotalStorePhysicalLinkMaterial.boot q heads tape none none
  obtain ⟨storeFinish,all,count,work,finalLink,countEq,printed⟩:=
    texActualTotalStorePhysicalReplayWorkMaterial program blank commands report coins deterministic paid (2*n+1) link path interval
  have final:=texActualTotalStoreLinkedReadyMaterial finalLink n ready cursor ordinal
  have countN:count=n:=by
    change storeFinish.work.header.ordinal=0+count at countEq
    omega
  subst count
  obtain ⟨finish,out,extra,cut,rowsEq⟩:=
    texEpochActualWorkHasFirstReplyCut M (fun i=>some (commands i)) coins paid n work
      ⟨Nat.zero_le _,Nat.le_of_eq final.2.symm⟩
  have clock:=trailing_observed_reply_cut_clock M (fun i=>some (commands i)) coins n paid cut
  have prefixCount:=texActualTotalStoreFirstCutCountMaterial M (fun i=>some (commands i)) coins n paid cut
  have prefixN:(out.filterMap TrailingReport.reply).length=n:=by
    change 0+(out.filterMap TrailingReport.reply).length=finish.work.header.ordinal at prefixCount
    omega
  have allN:(all.filterMap TrailingReport.reply).length=n:=by
    rw [printed]
    exact texActualTotalStoreReportIntervalLengthMaterial _ n 0
  have wholeEq:all.filterMap TrailingReport.reply=
      out.filterMap TrailingReport.reply++extra.filterMap TrailingReport.reply:=by
    rw [rowsEq,List.filterMap_append]
  have zeroExtra:(extra.filterMap TrailingReport.reply).length=0:=by
    have l:=congrArg List.length wholeEq
    rw [List.length_append,allN,prefixN] at l
    omega
  have emptyExtra:extra.filterMap TrailingReport.reply=[]:=List.length_eq_zero_iff.mp zeroExtra
  have prefixEq:out.filterMap TrailingReport.reply=all.filterMap TrailingReport.reply:=by
    rw [wholeEq,emptyExtra,List.append_nil]
  have answerEq:(fun i=>texActualTotalStoreReplyMaterial blank (commands i) (report (2*i)))=
      (fun i j=>originalVirtualStoreLogicalReply (commands i j) (texActualTotalStoreLogicalStageMaterial commands i j)):=by
    funext i
    rw [show report (2*i)=texActualVirtualPreReport (texActualTotalStoreStageMaterial blank commands i) from
      texActualTotalStoreExpectedEvenMaterial blank commands i]
    exact texActualTotalStoreWordReplyMaterial blank commands i
  refine ⟨finish,out,cut,?_,?_⟩
  · rw [prefixEq,printed,answerEq]
    rfl
  · intro row member seen found
    have h:=clock.2.2 row member
    exact Nat.lt_of_le_of_lt ((h.2.2 seen found).2.1) h.2.1

end TwoTapes.Physical.Preparation
