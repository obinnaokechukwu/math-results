module
public import WindowTexActualCausalStrictSlotDatumMaterial
public import WindowTexActualMeasuredMountedOriginalFieldsAndProperMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
public import WindowTexActualQuietPhysicalWorkConcatMaterial
public import WindowTexActualVirtualEventChronologyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Same actual first post: reset, cue79, the complete all-lane
bank, and ready/decision. Every seed is the physically reached
endpoint of the preceding paid segment. Native actual live-mode
facts give quiet Work for cue and all lanes; the originally measured
reset and ready/decision supply their literal quiet Work. This
retains exact original fields, proper address, and actual parent
lease through the whole post and its actual quiet report list. -/
theorem texActualFirstPostFourPhysicalPhasesQuietWorkMaterial
    {q u v a b k g:Nat}{α β:Type}
    (S:Table q a b) (zero returned:Fin q) (launch:Fin u) (high:Fin a→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (fixed:Fin v) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (resumed:Configuration q a b) (resetPaid cuePaid lanePaid tailPaid priorPaid:Nat)
    (Aobs:Fin a→α) (Bobs:Fin b→β) (ownsA ownsB:Int→ Prop)
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (priorRows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let wrap:=fun c:Configuration q a b=>texActualNonrootPhysicalWrap (u:=u) c fixed ordinal coin cursor latch
    let reset:=run S resumed resetPaid
    let cue:=run S reset cuePaid
    let ready:=run S cue lanePaid
    let total:=resetPaid+cuePaid+lanePaid+tailPaid
    let held:=fun (c:Configuration q a b) (paid:Nat)=>∀t≤paid,
      (∀z,Aobs ((run S c t).tapeA z)=Aobs (c.tapeA z)) ∧
      (∀z,Bobs ((run S c t).tapeB z)=Bobs (c.tapeB z)) ∧
      (run S c t).state≠returned
    let quiet:=fun (c:Configuration q a b) (paid:Nat)=>∀t≤paid,Work t (wrap c)=
      some (wrap (run S c t),texTwoTapeOriginalQuietReports (run S c) cursor ordinal 0 t)
    Work priorPaid origin=some (wrap resumed,priorRows) →
    (∀t≤priorPaid+total,∀ z rs,Work t origin=some (z,rs)→ ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) →
    quiet resumed resetPaid → quiet ready tailPaid →
    (∀t<cuePaid,(run S reset t).state≠zero) →
    (∀t<lanePaid,(run S cue t).state≠zero) →
    held resumed resetPaid → held reset cuePaid → held cue lanePaid → held ready tailPaid →
    quiet resumed total ∧ held resumed total ∧
    (∀t≤total,ownsA (run S resumed t).headA∧ownsB (run S resumed t).headB) ∧
    run S resumed total=run S ready tailPaid ∧
    texActualPhysicalEventTrace (texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g))
      (Reply:=Fin k→Fin g) (run S resumed) cursor ordinal 0 total)=[] :=by
  intro P Work wrap reset cue ready total held quiet prior owner resetQuiet tailQuiet cueLive laneLive resetFields cueFields laneFields tailFields
  have cueQuiet:quiet reset cuePaid:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit fixed reset
    source coins ordinal coin cursor cuePaid latch cueLive
  have laneQuiet:quiet cue lanePaid:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit fixed cue
    source coins ordinal coin cursor lanePaid latch laneLive
  have cueEq:run S resumed (resetPaid+cuePaid)=cue:=texActualPhysicalRunAddMaterial S resumed resetPaid cuePaid
  have readyEq:run S resumed (resetPaid+cuePaid+lanePaid)=ready:=by
    rw [texActualPhysicalRunAddMaterial S resumed, cueEq]
  have finalEq:run S resumed total=run S ready tailPaid:=by
    change run S resumed (resetPaid+cuePaid+lanePaid+tailPaid)=run S ready tailPaid
    rw [texActualPhysicalRunAddMaterial S resumed,readyEq]
  have work1:=texActualQuietPhysicalWorkConcatEveryPrefixMaterial S resumed (originalPaperPreDriver P) source coins wrap cursor ordinal resetPaid cuePaid
    resetQuiet cueQuiet
  have laneActual:quiet (run S resumed (resetPaid+cuePaid)) lanePaid:=by rw [cueEq]; exact laneQuiet
  have work2:=texActualQuietPhysicalWorkConcatEveryPrefixMaterial S resumed (originalPaperPreDriver P) source coins wrap cursor ordinal
    (resetPaid+cuePaid) lanePaid work1 laneActual
  have tailActual:quiet (run S resumed (resetPaid+cuePaid+lanePaid)) tailPaid:=by rw [readyEq]; exact tailQuiet
  have workAll:quiet resumed total:=texActualQuietPhysicalWorkConcatEveryPrefixMaterial S resumed (originalPaperPreDriver P) source coins wrap cursor ordinal
    (resetPaid+cuePaid+lanePaid) tailPaid work2 tailActual
  have fields1:=texActualAdjacentOriginalFieldsAndProperJoinMaterial S resumed reset resetPaid cuePaid Aobs Bobs returned rfl resetFields cueFields
  have fields2:=texActualAdjacentOriginalFieldsAndProperJoinMaterial S resumed cue (resetPaid+cuePaid) lanePaid Aobs Bobs returned cueEq fields1 laneFields
  have fieldsAll:held resumed total:=texActualAdjacentOriginalFieldsAndProperJoinMaterial S resumed ready
    (resetPaid+cuePaid+lanePaid) tailPaid Aobs Bobs returned readyEq fields2 tailFields
  have visits:∀t≤total,ownsA (run S resumed t).headA∧ownsB (run S resumed t).headB:=by
    intro t ht
    have joined:=texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins priorPaid t origin (wrap resumed)
      (wrap (run S resumed t)) priorRows (texTwoTapeOriginalQuietReports (run S resumed) cursor ordinal 0 t) prior (workAll t ht)
    exact owner (priorPaid+t) (Nat.add_le_add_left ht priorPaid) _ _ joined
  exact ⟨workAll,fieldsAll,visits,finalEq,texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) (run S resumed) cursor ordinal 0 total⟩

end TwoTapes.Physical.Preparation
