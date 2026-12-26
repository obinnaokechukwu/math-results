module
public import WindowTexActualCausalStrictSlotDatumMaterial
public import WindowTexActualRunWorkPrefixJoinMaterial
public import WindowTexActualVirtualExitPrependMeasuredQuietMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Recover the actual two caller ticks, and the strict child's
original virtual exit, from the same measured strict Work and
same attained child-plus-caller Work. The two ticks echo physical
B and contribute no events. No new child election or future row. -/
theorem texActualMovingStrictCallerSlicesFromMeasuredReceiptMaterial {q u v a b k g:Nat}
    (S:Table q a b)
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (L cursor ordinal coin paid cur ord co:Nat) (D0:Int)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool)
    (child finish:Configuration q a b) (ctrl virt:Fin v)
    (latch lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical out:TexActualVirtualRecordMaterial k g)
    (rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) :
    let R:=run S finish
    let resumed:=R 2
    let start:=texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch
    let wrap (c:Configuration q a b):=texActualNonrootPhysicalWrap (u:=u) c virt ord co cur lat
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let quiet:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) R cur ord 0 2
    Work paid start=some (wrap finish,rows) →
    Work (paid+2) start=some (wrap resumed,rows++quiet) →
    resumed.tapeB=finish.tapeB →
    TexActualVirtualExitMaterial source L cursor D0 read marked child resumed logical out (rows++quiet) →
    Work 2 (wrap finish)=some (wrap resumed,quiet) ∧
      TexActualVirtualExitMaterial source L cursor D0 read marked child finish logical out rows :=by
  intro R resumed start wrap Work quiet strict combined echo exit
  obtain ⟨mid,before,after,left,right,allRows⟩:=
    texActualRunWorkSplitAtMaterial (originalPaperPreDriver P) source coins paid 2 combined
  change Work paid start=some (mid,before) at left
  change Work 2 mid=some (wrap resumed,after) at right
  rw [strict] at left
  have pair:(wrap finish,rows)=(mid,before):=Option.some.inj left
  have stateEq:wrap finish=mid:=congrArg Prod.fst pair
  have beforeEq:rows=before:=congrArg Prod.snd pair
  rw [←beforeEq] at allRows
  have afterEq:quiet=after:=List.append_cancel_left allRows
  have caller:Work 2 (wrap finish)=some (wrap resumed,quiet):=by
    rw [stateEq,afterEq]
    exact right
  obtain ⟨reports,virtual,events,inlet,attained⟩:=exit
  have noEvents:texActualPhysicalEventTrace quiet=[]:=
    texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) R cur ord 0 2
  rw [texActualPhysicalEventTraceAppend,noEvents,List.append_nil] at events
  have finalChart:TexActualVirtualStationaryColumns L read marked (fun i=>finish.tapeB (D0+Int.ofNat i.val)) logical out:=by
    rw [←echo]
    exact attained
  exact ⟨caller,⟨reports,virtual,events,inlet,finalChart⟩⟩

end TwoTapes.Physical.Preparation
