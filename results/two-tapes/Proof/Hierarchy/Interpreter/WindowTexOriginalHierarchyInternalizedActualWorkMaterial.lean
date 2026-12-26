module
public import WindowTexOriginalHierarchyInternalizedCommandRowsMaterial
public import WindowTexActualEpochPreDriverCursorClock
public import WindowTexOriginalHierarchyInternalizedStateLiftMaterial
public import WindowTexActualEpochFirstReplyCutWorkMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The ordinary physical view of an attained native staged scan.
The default symbol is irrelevant on each successfully scanned cell;
other addresses can harmlessly be totalized by the fixed blank. -/
theorem texHierarchyTotalizedSuccessfulScanMaterial {p : Nat} {Q Sym Cmd : Type}
    (blank : Sym) (c : TrailingState p Q Sym Cmd) (xs : Fin p→Sym)
    (scan : scannedSymbols c.work=some xs):
    (fun i=>(c.work.tape (i,c.work.header.heads i)).getD blank)=xs :=by
  unfold scannedSymbols at scan
  by_cases full : ∀ i,(c.work.tape (i,c.work.header.heads i)).isSome
  · rw [dite_eq_left full] at scan
    have exactScan:=Option.some.inj scan
    funext i
    rw [←exactScan]
    exact (Option.get_eq_getD _).symm
  · rw [dite_eq_right full] at scan
    contradiction

/-- Actual original pre-driver working tick projected onto its
complete physical write/heads, next phase, cursor and reply. The
proof unfolds the real no-coin original pre-driver and its native
physical advance on this very scan. -/
theorem texHierarchyPreDriverWorkingStepProjectionMaterial {k g : Nat} {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (current next : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (report : TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
    (q : Q) (xs : Fin 2→Sym) (mode : current.work.header.control=.working q)
    (scan : scannedSymbols current.work=some xs) (noCoin : P.asks q xs=false)
    (actual : trailingStep (originalPaperPreDriver P) source coins current=some (next,report)):
    let raw:=P.workTick q xs none
    let phase:=match raw.reply with
      | none=>OriginalPaperPreDriverPhase.working raw.control
      | some _=>OriginalPaperPreDriverPhase.inputReady raw.control
    next.work.header.control=phase ∧ next.cursor=current.cursor ∧
    next.work.header.heads=(fun i=>current.work.header.heads i+(raw.move i).offset) ∧
    next.work.tape=(fun z=>if z.2=current.work.header.heads z.1 then some (raw.write z.1) else current.work.tape z) ∧
    report.reply=raw.reply :=by
  intro raw phase
  let M:=originalPaperPreDriver P
  let observe:=fun t : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)) ×
      TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)=>
    (t.1.work.header.control,t.1.cursor,t.1.work.header.heads,t.1.work.tape,t.2.reply)
  have projected:=congrArg (fun v=>v.map observe) actual
  have literal : (trailingStep M source coins current).map observe=
      some (phase,current.cursor,(fun i=>current.work.header.heads i+(raw.move i).offset),
        (fun z=>if z.2=current.work.header.heads z.1 then some (raw.write z.1) else current.work.tape z),raw.reply):=by
    simp [M,trailingStep,scan,collectTrailingSample,originalPaperPreDriver,mode,
      originalPaperPortCoinRequest,noCoin,originalPaperPreWorkLift,raw,phase,observe,advance]
    cases heard : (P.workTick q xs none).reply <;> rfl
  have eq:=Option.some.inj (projected.symm.trans literal)
  exact ⟨congrArg Prod.fst eq,congrArg (fun x=>x.2.1) eq,congrArg (fun x=>x.2.2.1) eq,
    congrArg (fun x=>x.2.2.2.1) eq,congrArg (fun x=>x.2.2.2.2) eq⟩

/-- The actual original consultation/accept tick consumes the one
available command at the cursor and echoes the physical scanned
symbols, with unchanged heads and no new report. This provides the
precise physical seam for replacing external consultation by the
single finite queued command. -/
theorem texHierarchyPreDriverAcceptStepProjectionMaterial {k g : Nat} {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (current next : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (report : TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
    (q : Q) (xs : Fin 2→Sym) (cmd : OriginalPaperParallelAction k (Fin g))
    (mode : current.work.header.control=.inputReady q) (scan : scannedSymbols current.work=some xs)
    (clock : texEpochPreDriverCursorClock current) (present : source current.cursor=some cmd)
    (actual : trailingStep (originalPaperPreDriver P) source coins current=some (next,report)):
    next.work.header.control=.working (P.accept q cmd) ∧ next.cursor=current.cursor+1 ∧
    next.work.header.heads=current.work.header.heads ∧
    next.work.tape=(fun z=>if z.2=current.work.header.heads z.1 then some (xs z.1) else current.work.tape z) ∧
    report.reply=none :=by
  let M:=originalPaperPreDriver P
  let observe:=fun t : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)) ×
      TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)=>
    (t.1.work.header.control,t.1.cursor,t.1.work.header.heads,t.1.work.tape,t.2.reply)
  have projected:=congrArg (fun v=>v.map observe) actual
  have ordinal : current.work.header.ordinal=current.cursor+1:=by simpa [texEpochPreDriverCursorClock,mode] using clock
  have legal : current.cursor≤current.work.header.ordinal:=by rw [ordinal];exact Nat.le_succ _
  have consulted : checkedConsult source current.cursor current.work.header.ordinal=some ⟨current.cursor,cmd⟩:=by
    simp only [checkedConsult,ite_eq_left legal,present,Option.map_some]
  have literal : (trailingStep M source coins current).map observe=
      some (.working (P.accept q cmd),current.cursor+1,current.work.header.heads,
        (fun z=>if z.2=current.work.header.heads z.1 then some (xs z.1) else current.work.tape z),none):=by
    simp [M,trailingStep,scan,collectTrailingSample,originalPaperPreDriver,mode,consulted,observe,advance,
      TwoTapes.StagedDecoder.Motion.offset]
  have eq:=Option.some.inj (projected.symm.trans literal)
  exact ⟨congrArg Prod.fst eq,congrArg (fun x=>x.2.1) eq,congrArg (fun x=>x.2.2.1) eq,
    congrArg (fun x=>x.2.2.2.1) eq,congrArg (fun x=>x.2.2.2.2) eq⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- From the actual original no-coin working tick and its true
ordinary reference report, the internalized ordinary table takes
exactly the same physical step and enters the same state lift.
All work tape cells and heads agree at the reached endpoint. -/
theorem texHierarchyInternalizedActualWorkingStepMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k R (Fin g)) (blank : Sym)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (current next : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (report : TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
    (q : Q) (xs : Fin 2→Sym) (mode : current.work.header.control=.working q)
    (scan : scannedSymbols current.work=some xs) (noCoin : P.asks q xs=false)
    (actual : trailingStep (originalPaperPreDriver P) source coins current=some (next,report))
    (trueReport : ∀ r,report.reply=some r→
      r=texHierarchyOrdinaryScanMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) current.cursor initial)):
    texHierarchyOrdinaryStepMaterial (texHierarchyInternalizedTableMaterial P V answer)
      (texHierarchyInternalizedConfigurationMaterial V answer initial blank current)=
      texHierarchyInternalizedConfigurationMaterial V answer initial blank next :=by
  let raw:=P.workTick q xs none
  obtain ⟨phase,cursor,heads,tape,reply⟩:=
    texHierarchyPreDriverWorkingStepProjectionMaterial P source coins current next report q xs mode scan noCoin actual
  have truth : ∀ r,raw.reply=some r→
      r=texHierarchyOrdinaryScanMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) current.cursor initial):=
    fun r eq=>trueReport r (reply.trans eq)
  have row : texHierarchyInternalizedTableMaterial P V answer
      (texHierarchyInternalizedPhaseMaterial V answer initial current.cursor current.work.header.control) xs=
      ⟨texHierarchyInternalizedPhaseMaterial V answer initial next.cursor next.work.header.control,raw.write,raw.move⟩:=by
    rw [mode,cursor,phase]
    exact texHierarchyInternalizedReferenceWorkingRowMaterial P V answer initial current.cursor q xs truth
  exact texHierarchyInternalizedLiftPhysicalRowMaterial P V answer initial blank current next xs raw.write raw.move
    (texHierarchyTotalizedSuccessfulScanMaterial blank current xs scan) row heads tape

/-- The actual external source consultation has been replaced by the
single finite internally queued command from the ordinary reference.
This is still exactly the same original paid physical accept row;
both physical tapes and heads match the original run. -/
theorem texHierarchyInternalizedActualAcceptStepMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k R (Fin g)) (blank : Sym) (coins : CoinTable)
    (current next : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (report : TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
    (q : Q) (xs : Fin 2→Sym) (mode : current.work.header.control=.inputReady q)
    (scan : scannedSymbols current.work=some xs) (clock : texEpochPreDriverCursorClock current)
    (notHalted : answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) current.cursor initial).state=none)
    (actual : trailingStep (originalPaperPreDriver P) (texHierarchyOrdinaryVirtualScheduleMaterial V initial) coins current=some (next,report)):
    texHierarchyOrdinaryStepMaterial (texHierarchyInternalizedTableMaterial P V answer)
      (texHierarchyInternalizedConfigurationMaterial V answer initial blank current)=
      texHierarchyInternalizedConfigurationMaterial V answer initial blank next :=by
  let curr:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) current.cursor initial
  let cmd:=texHierarchyOrdinaryParallelActionMaterial (V curr.state (texHierarchyOrdinaryScanMaterial curr))
  have present : texHierarchyOrdinaryVirtualScheduleMaterial V initial current.cursor=some cmd:=rfl
  obtain ⟨phase,cursor,heads,tape,_⟩:=
    texHierarchyPreDriverAcceptStepProjectionMaterial P (texHierarchyOrdinaryVirtualScheduleMaterial V initial) coins current next report
      q xs cmd mode scan clock present actual
  have row : texHierarchyInternalizedTableMaterial P V answer
      (texHierarchyInternalizedPhaseMaterial V answer initial current.cursor current.work.header.control) xs=
      ⟨texHierarchyInternalizedPhaseMaterial V answer initial next.cursor next.work.header.control,xs,fun _=>.stay⟩:=by
    rw [mode,cursor,phase]
    exact texHierarchyInternalizedReferenceAcceptRowMaterial P V answer initial current.cursor q xs notHalted
  have parked : next.work.header.heads=(fun i=>current.work.header.heads i+(TwoTapes.StagedDecoder.Motion.stay).offset):=by
    rw [heads]
    funext i
    exact (Int.add_zero _).symm
  exact texHierarchyInternalizedLiftPhysicalRowMaterial P V answer initial blank current next xs xs (fun _=>.stay)
    (texHierarchyTotalizedSuccessfulScanMaterial blank current xs scan) row parked tape

/-- One actual same-source physical tick before the ordinary
virtual halt is matched by the finite internalized controller;
the final report row itself can produce the actual terminal verdict.
The reference source is for the proof relation, never an input to
the ordinary compiled table. -/
theorem texHierarchyInternalizedActualStepMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k R (Fin g)) (blank : Sym) (coins : CoinTable)
    (current next : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (report : TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
    (noCoin : ∀ q xs,P.asks q xs=false) (clock : texEpochPreDriverCursorClock current)
    (notHaltedOnAccept : ∀ q,current.work.header.control = .inputReady q →
      answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) current.cursor initial).state=none)
    (actual : trailingStep (originalPaperPreDriver P) (texHierarchyOrdinaryVirtualScheduleMaterial V initial) coins current=some (next,report))
    (truth : ∀ r,report.reply = some r → r = texHierarchyOrdinaryScanMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) report.ordinalBefore initial)):
    texHierarchyOrdinaryStepMaterial (texHierarchyInternalizedTableMaterial P V answer)
      (texHierarchyInternalizedConfigurationMaterial V answer initial blank current)=
      texHierarchyInternalizedConfigurationMaterial V answer initial blank next :=by
  cases scan : scannedSymbols current.work with
  | none=>simp [trailingStep,scan] at actual
  | some xs=>
    cases mode : current.work.header.control with
    | working q=>
      have ord : current.work.header.ordinal=current.cursor:=by simpa [texEpochPreDriverCursorClock,mode] using clock
      have reported:=(trailing_step_preserves_report_clock (originalPaperPreDriver P)
        (texHierarchyOrdinaryVirtualScheduleMaterial V initial) coins actual).2.1
      have sameDate : report.ordinalBefore=current.cursor:=reported.trans ord
      exact texHierarchyInternalizedActualWorkingStepMaterial P V answer initial blank
        (texHierarchyOrdinaryVirtualScheduleMaterial V initial) coins current next report q xs mode scan (noCoin q xs) actual
        (fun r h=>by simpa only [sameDate] using truth r h)
    | inputReady q=>
      exact texHierarchyInternalizedActualAcceptStepMaterial P V answer initial blank coins current next report q xs mode scan clock
        (notHaltedOnAccept q mode) actual

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The genuine attained original Work trace up through the first
ordinary virtual halt report replays in the actual internalized
ordinary finite-control program, with exactly the same number of
primitive physical instructions. At every step, the source is only
the reference schedule for the proof. The compiled ordinary table
computes its own one pending command and never receives a schedule.

Every report used here must be an actual correct reference report,
and all paid rows lie before the requested reply cutoff. These are
the precise clauses later derived from the verified finite-input
online endpoint. -/
theorem texHierarchyInternalizedActualWorkMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k R (Fin g)) (blank : Sym) (coins : CoinTable)
    (T paid : Nat)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (noCoin : ∀ q xs,P.asks q xs=false)
    (haltBefore : ∀ j<T,answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) j initial).state=none)
    (clock : texEpochPreDriverCursorClock start)
    (actual : texUnitOriginalRunWork (originalPaperPreDriver P) (texHierarchyOrdinaryVirtualScheduleMaterial V initial) coins paid start=
      some (finish,rows))
    (bounded : ∀ row∈rows,row.ordinalBefore<T+1)
    (truth : ∀ row∈rows,∀ r,row.reply = some r → r = texHierarchyOrdinaryScanMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) row.ordinalBefore initial)):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyInternalizedTableMaterial P V answer)) paid
      (texHierarchyInternalizedConfigurationMaterial V answer initial blank start)=
      texHierarchyInternalizedConfigurationMaterial V answer initial blank finish :=by
  induction paid generalizing start finish rows with
  | zero=>
    change some (start,[])=some (finish,rows) at actual
    have same : start=finish:=congrArg Prod.fst (Option.some.inj actual)
    rw [←same]
    rfl
  | succ paid ih=>
    cases step : trailingStep (originalPaperPreDriver P) (texHierarchyOrdinaryVirtualScheduleMaterial V initial) coins start with
    | none=>simp [texUnitOriginalRunWork,step] at actual
    | some tick=>
      obtain ⟨next,row⟩:=tick
      cases tail : texUnitOriginalRunWork (originalPaperPreDriver P) (texHierarchyOrdinaryVirtualScheduleMaterial V initial) coins paid next with
      | none=>simp [texUnitOriginalRunWork,step,tail] at actual
      | some result=>
        obtain ⟨endState,rest⟩:=result
        have pair : (endState,row::rest)=(finish,rows):=Option.some.inj (by simpa [texUnitOriginalRunWork,step,tail] using actual)
        have endEq : endState=finish:=congrArg Prod.fst pair
        have rowEq : row::rest=rows:=congrArg Prod.snd pair
        subst finish
        subst rows
        have rowClock:=trailing_step_preserves_report_clock (originalPaperPreDriver P)
          (texHierarchyOrdinaryVirtualScheduleMaterial V initial) coins step
        have nextClock:=(texEpochPreDriverActualStepCursorClock P (texHierarchyOrdinaryVirtualScheduleMaterial V initial) coins clock step).1
        have notHaltedOnAccept : ∀ q,start.work.header.control = .inputReady q →
            answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) start.cursor initial).state=none:=by
          intro q mode
          have ready : start.work.header.ordinal=start.cursor+1:=by simpa [texEpochPreDriverCursorClock,mode] using clock
          have beforeCut:=bounded row List.mem_cons_self
          have ord:=rowClock.2.1
          exact haltBefore start.cursor (by omega)
        have sameStep:=texHierarchyInternalizedActualStepMaterial P V answer initial blank coins start next row
          noCoin clock notHaltedOnAccept step (truth row List.mem_cons_self)
        have sameTail:=ih next endState rest nextClock tail (fun r mem=>bounded r (List.mem_cons_of_mem row mem))
          (fun r mem=>truth r (List.mem_cons_of_mem row mem))
        rw [texHierarchyPrimitiveRunMaterial,sameStep]
        exact sameTail

end TwoTapes.Physical.Preparation
