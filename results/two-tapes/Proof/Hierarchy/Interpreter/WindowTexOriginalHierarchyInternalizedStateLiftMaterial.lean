module
public import WindowTexOriginalHierarchyInternalizedCommandRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Mathematical reference control at a native online cutoff. A
working boundary stores the ordinary source state at its actual
cursor. A reported but not yet accepted boundary stores precisely
the next virtual control and its one computed parallel command, or
the actual virtual halt. The date is only in this simulation
relation; the actual compiled table itself has no date input. -/
def texHierarchyInternalizedPhaseMaterial {Q R : Type} {k g : Nat}
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k R (Fin g)) (date : Nat)
    (phase : OriginalPaperPreDriverPhase Q):
    TexHierarchyInternalizedControlMaterial Q R k g :=
  let curr:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) date initial
  match phase with
  | .working q=>.working q curr.state
  | .inputReady q=>match answer curr.state with
    | some b=>.halted b
    | none=>
      let row:=V curr.state (texHierarchyOrdinaryScanMaterial curr)
      .accepting q row.state (texHierarchyOrdinaryParallelActionMaterial row)

def texHierarchyInternalizedConfigurationMaterial {Q R Sym : Type} {k g : Nat}
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k R (Fin g)) (blank : Sym)
    (s : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g))):
    TexHierarchyOrdinaryConfigurationMaterial 2 (TexHierarchyInternalizedControlMaterial Q R k g) Sym:=
  ⟨texHierarchyInternalizedPhaseMaterial V answer initial s.cursor s.work.header.control,
    s.work.header.heads,fun z=>(s.work.tape z).getD blank⟩

/-- After an actual working row, the native phase transition
and its one true pre-report determine exactly the new ordinary
finite control. This includes the first halt report, on which
there is no additional accepted command. -/
theorem texHierarchyInternalizedReferenceWorkingRowMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k R (Fin g)) (date : Nat) (q : Q) (xs : Fin 2→Sym)
    (truth : ∀ report,(P.workTick q xs none).reply=some report →
      report=texHierarchyOrdinaryScanMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) date initial)):
    let raw:=P.workTick q xs none
    let phase:=match raw.reply with
      | none=>OriginalPaperPreDriverPhase.working raw.control
      | some _=>OriginalPaperPreDriverPhase.inputReady raw.control
    texHierarchyInternalizedTableMaterial P V answer (texHierarchyInternalizedPhaseMaterial V answer initial date (.working q)) xs=
      ⟨texHierarchyInternalizedPhaseMaterial V answer initial date phase,raw.write,raw.move⟩ :=by
  intro raw phase
  let curr:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) date initial
  change texHierarchyInternalizedTableMaterial P V answer (.working q curr.state) xs=_
  cases heard : raw.reply with
  | none=>
    have phaseEq : phase=.working raw.control:=by
      change (match raw.reply with
        | none=>OriginalPaperPreDriverPhase.working raw.control
        | some _=>OriginalPaperPreDriverPhase.inputReady raw.control)=_
      rw [heard]
    have liftedPhase : texHierarchyInternalizedPhaseMaterial V answer initial date phase=.working raw.control curr.state:=by
      rw [phaseEq]
      rfl
    rw [liftedPhase]
    exact texHierarchyInternalizedQuietRowMaterial P V answer q curr.state xs heard
  | some report=>
    have correct : report=texHierarchyOrdinaryScanMaterial curr:=truth report heard
    have phaseEq : phase=.inputReady raw.control:=by
      change (match raw.reply with
        | none=>OriginalPaperPreDriverPhase.working raw.control
        | some _=>OriginalPaperPreDriverPhase.inputReady raw.control)=_
      rw [heard]
    cases halted : answer curr.state with
    | none=>
      have liftedPhase : texHierarchyInternalizedPhaseMaterial V answer initial date phase=
          .accepting raw.control (V curr.state report).state
            (texHierarchyOrdinaryParallelActionMaterial (V curr.state report)):=by
        rw [phaseEq,correct]
        change (match answer curr.state with
          | some b=>TexHierarchyInternalizedControlMaterial.halted b
          | none=>.accepting raw.control (V curr.state (texHierarchyOrdinaryScanMaterial curr)).state
            (texHierarchyOrdinaryParallelActionMaterial (V curr.state (texHierarchyOrdinaryScanMaterial curr))))=_
        rw [halted]
      rw [liftedPhase]
      exact texHierarchyInternalizedReportRowMaterial P V answer q curr.state xs report heard halted
    | some b=>
      have liftedPhase : texHierarchyInternalizedPhaseMaterial V answer initial date phase=.halted b:=by
        rw [phaseEq]
        change (match answer curr.state with
          | some b=>TexHierarchyInternalizedControlMaterial.halted b
          | none=>.accepting raw.control (V curr.state (texHierarchyOrdinaryScanMaterial curr)).state
            (texHierarchyOrdinaryParallelActionMaterial (V curr.state (texHierarchyOrdinaryScanMaterial curr))))=_
        rw [halted]
      rw [liftedPhase]
      exact texHierarchyInternalizedHaltRowMaterial P V answer q curr.state xs report b heard halted

/-- On the genuine next input-ready row, the queued finite action
is accepted and its virtual control is exactly the ordinary
source state at the next actual cursor. -/
theorem texHierarchyInternalizedReferenceAcceptRowMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k R (Fin g)) (date : Nat) (q : Q) (xs : Fin 2→Sym)
    (notHalted : answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) date initial).state=none):
    let curr:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) date initial
    let cmd:=texHierarchyOrdinaryParallelActionMaterial (V curr.state (texHierarchyOrdinaryScanMaterial curr))
    texHierarchyInternalizedTableMaterial P V answer (texHierarchyInternalizedPhaseMaterial V answer initial date (.inputReady q)) xs=
      ⟨texHierarchyInternalizedPhaseMaterial V answer initial (date+1) (.working (P.accept q cmd)),xs,fun _=>.stay⟩ :=by
  intro curr cmd
  have phaseEq : texHierarchyInternalizedPhaseMaterial V answer initial date (.inputReady q)=
      .accepting q (V curr.state (texHierarchyOrdinaryScanMaterial curr)).state cmd:=by
    change (match answer curr.state with
      | some b=>TexHierarchyInternalizedControlMaterial.halted b
      | none=>.accepting q (V curr.state (texHierarchyOrdinaryScanMaterial curr)).state cmd)=_
    have live : answer curr.state=none:=notHalted
    rw [live]
  have nextPhase : texHierarchyInternalizedPhaseMaterial V answer initial (date+1) (.working (P.accept q cmd))=
      .working (P.accept q cmd) (V curr.state (texHierarchyOrdinaryScanMaterial curr)).state:=by
    change TexHierarchyInternalizedControlMaterial.working (P.accept q cmd)
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) (date+1) initial).state=_
    rw [texHierarchyPrimitiveRunLastStepMaterial]
    rfl
  rw [phaseEq,nextPhase]
  rfl

/-- Transfer the exact measured old physical row into the ordinary
configuration relation. This is a full tape/address equality, not
only equality of scanned words or final head positions. -/
theorem texHierarchyInternalizedLiftPhysicalRowMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k R (Fin g)) (blank : Sym)
    (current next : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (xs write : Fin 2→Sym) (move : Fin 2→TwoTapes.StagedDecoder.Motion)
    (scanned : texHierarchyOrdinaryScanMaterial (texHierarchyInternalizedConfigurationMaterial V answer initial blank current)=xs)
    (row : texHierarchyInternalizedTableMaterial P V answer
      (texHierarchyInternalizedPhaseMaterial V answer initial current.cursor current.work.header.control) xs=
      ⟨texHierarchyInternalizedPhaseMaterial V answer initial next.cursor next.work.header.control,write,move⟩)
    (heads : next.work.header.heads=(fun i=>current.work.header.heads i+(move i).offset))
    (tape : next.work.tape=(fun z=>if z.2=current.work.header.heads z.1 then some (write z.1) else current.work.tape z)):
    texHierarchyOrdinaryStepMaterial (texHierarchyInternalizedTableMaterial P V answer)
      (texHierarchyInternalizedConfigurationMaterial V answer initial blank current)=
      texHierarchyInternalizedConfigurationMaterial V answer initial blank next :=by
  let old:=texHierarchyInternalizedConfigurationMaterial V answer initial blank current
  have stepped : texHierarchyOrdinaryStepMaterial (texHierarchyInternalizedTableMaterial P V answer) old=
      ⟨texHierarchyInternalizedPhaseMaterial V answer initial next.cursor next.work.header.control,
        fun i=>current.work.header.heads i+(move i).offset,
        fun z=>if z.2=current.work.header.heads z.1 then write z.1 else (current.work.tape z).getD blank⟩:=by
    have rowNew : texHierarchyInternalizedTableMaterial P V answer old.state
        (texHierarchyOrdinaryScanMaterial old)=
          ⟨texHierarchyInternalizedPhaseMaterial V answer initial next.cursor next.work.header.control,write,move⟩:=by
      change texHierarchyInternalizedTableMaterial P V answer
        (texHierarchyInternalizedPhaseMaterial V answer initial current.cursor current.work.header.control)
        (texHierarchyOrdinaryScanMaterial (texHierarchyInternalizedConfigurationMaterial V answer initial blank current))=_
      rw [scanned]
      exact row
    unfold texHierarchyOrdinaryStepMaterial
    rw [rowNew]
    rfl

  change texHierarchyOrdinaryStepMaterial (texHierarchyInternalizedTableMaterial P V answer) old=_
  rw [stepped]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · exact heads.symm
  · funext z
    change (if z.2=current.work.header.heads z.1 then write z.1 else (current.work.tape z).getD blank)=(next.work.tape z).getD blank
    rw [tape]
    by_cases atHead : z.2=current.work.header.heads z.1 <;> simp [atHead]

end TwoTapes.Physical.Preparation
