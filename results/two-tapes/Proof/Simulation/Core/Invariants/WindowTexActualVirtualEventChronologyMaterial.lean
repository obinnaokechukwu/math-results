module
public import WindowTexActualVirtualRecordAndRoundMaterial
public import WindowTexUnitOriginalPortTwoPaidTicks
public import WindowTexTwoTapeOriginalQuietWorkSegment
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The exact external events of Section 2. A simultaneous report
and consultation is a distinct bad event, never silently ordered
as two legal events. Work-only rows contribute no virtual event. -/
inductive TexActualVirtualRoundEvent (k g : Nat) where
  | report (symbols : Fin k→Fin g)
  | intake (command : LatchedInput (OriginalPaperParallelAction k (Fin g)))
  | bad

def texActualPhysicalRoundEvents {p k g : Nat}
    (row : TrailingReport p (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) :
    List (TexActualVirtualRoundEvent k g) :=
  match row.reply,row.consulted with
  | none,none => []
  | some reply,none => [.report reply]
  | none,some input => [.intake input]
  | some _,some _ => [.bad]

def texActualPhysicalEventTrace {p k g : Nat}
    (rows : List (TrailingReport p (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) :
    List (TexActualVirtualRoundEvent k g) :=
  rows.flatMap texActualPhysicalRoundEvents

theorem texActualPhysicalEventTraceAppend {p k g : Nat}
    (a b : List (TrailingReport p (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) :
    texActualPhysicalEventTrace (a++b)=texActualPhysicalEventTrace a++texActualPhysicalEventTrace b := by
  exact List.flatMap_append

/-- Match the real pre-reports from the virtual run to the *same*
contiguous source interval with its exact consultation positions.
An absent source command is not manufactured. Every expected report
precedes its own intake. This does not invent another virtual-state
trajectory: the input report list is from texActualVirtualRun. -/
def texActualExpectedEvents {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) :
    Nat→List (Fin k→Fin g)→Option (List (TexActualVirtualRoundEvent k g))
  | _,[] => some []
  | cursor,report::rest =>
    match source cursor with
    | none => none
    | some cmd =>
      (texActualExpectedEvents source (cursor+1) rest).map
        (fun tail=>TexActualVirtualRoundEvent.report report ::
          TexActualVirtualRoundEvent.intake ⟨cursor,cmd⟩ :: tail)

theorem texActualExpectedEventsJoin {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor : Nat)
    (left right : List (Fin k→Fin g)) (a b : List (TexActualVirtualRoundEvent k g))
    (first : texActualExpectedEvents source cursor left=some a)
    (second : texActualExpectedEvents source (cursor+left.length) right=some b) :
    texActualExpectedEvents source cursor (left++right)=some (a++b) := by
  induction left generalizing cursor a with
  | nil =>
    have same : ([] : List (TexActualVirtualRoundEvent k g))=a := Option.some.inj first
    subst a
    simpa only [List.nil_append,List.length_nil,Nat.add_zero] using second
  | cons report tail ih =>
    cases available : source cursor with
    | none => simp [texActualExpectedEvents,available] at first
    | some cmd =>
      cases suffix : texActualExpectedEvents source (cursor+1) tail with
      | none => simp [texActualExpectedEvents,available,suffix] at first
      | some events =>
        have same : TexActualVirtualRoundEvent.report report ::
            TexActualVirtualRoundEvent.intake ⟨cursor,cmd⟩ :: events=a := by
          apply Option.some.inj
          simpa only [texActualExpectedEvents,available,suffix,Option.map_some] using first
        subst a
        have date : cursor+(report::tail).length=cursor+1+tail.length := by
          simp only [List.length_cons]
          omega
        have second' : texActualExpectedEvents source (cursor+1+tail.length) right=some b := by
          rw [←date]
          exact second
        have joined:=ih (cursor+1) events suffix second'
        simp only [List.cons_append,texActualExpectedEvents,available,joined,Option.map_some]

/-- The two actual paid original driver ticks emit the original pre-move
report and then consult the exact available source command, in that
order and on the same work state. Cursor and ordinal advance once. -/
theorem texActualOriginalTwoTickEventTrace {p k g : Nat} {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram p k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s : TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (reportMode waitMode : Q) (xs : Fin p→Sym) (scan : Fin k→Fin g)
    (cmd : OriginalPaperParallelAction k (Fin g))
    (mode : s.work.header.control=.working reportMode)
    (scanned : scannedSymbols s.work=some xs)
    (seen : ∀ i,s.work.tape (i,s.work.header.heads i)=some (xs i))
    (noCoin : P.asks reportMode xs=false)
    (reportRow : P.workTick reportMode xs none=⟨waitMode,xs,fun _=>.stay,some scan⟩)
    (credit : s.cursor≤s.work.header.ordinal+1)
    (fresh : source s.cursor=some cmd) :
    ∃ accepted rows,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins 2 s=some (accepted,rows) ∧
      texActualPhysicalEventTrace rows=[.report scan,.intake ⟨s.cursor,cmd⟩] ∧
      accepted.cursor=s.cursor+1 ∧ accepted.work.header.ordinal=s.work.header.ordinal+1 := by
  let accepted : TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)) :=
    ⟨⟨⟨.working (P.accept waitMode cmd),s.work.header.heads,s.work.header.ordinal+1,0⟩,s.work.tape⟩,
      s.cursor+1,some ⟨s.cursor,cmd⟩⟩
  let reportTick : TrailingReport p (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g) :=
    ⟨s.cursor,s.work.header.heads,s.work.header.ordinal,none,none,some scan⟩
  let acceptTick : TrailingReport p (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g) :=
    ⟨s.cursor,s.work.header.heads,s.work.header.ordinal+1,none,some ⟨s.cursor,cmd⟩,none⟩
  have actual := texUnitOriginalPortTwoPaidTicks P source coins s reportMode waitMode xs scan cmd
    mode scanned seen noCoin reportRow credit fresh
  exact ⟨accepted,[reportTick,acceptTick],actual,rfl,rfl,rfl⟩

/-- Real measured quiet-work rows do not produce or consume a virtual
event. This includes the two actual nonroot caller return ticks. -/
theorem texActualQuietWorkNoVirtualEvents {q a b k g : Nat}
    (R : Nat→Configuration q a b) (cursor ordinal start n : Nat) :
    texActualPhysicalEventTrace (p:=2) (k:=k) (g:=g)
      (texTwoTapeOriginalQuietReports R cursor ordinal start n)=[] := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    change texActualPhysicalEventTrace
      (⟨cursor,texTwoTapeOriginalHeads (R start),ordinal,none,none,none⟩ ::
        texTwoTapeOriginalQuietReports R cursor ordinal (start+1) n)=_
    change ([] : List (TexActualVirtualRoundEvent k g)) ++
      texActualPhysicalEventTrace (texTwoTapeOriginalQuietReports R cursor ordinal (start+1) n)=[]
    rw [List.nil_append,ih]

end TwoTapes.Physical.Preparation
