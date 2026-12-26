module
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
public import WindowTexActualSelectedFixedProgramNoCoinMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Inline the ordinary source machine's finite control into the
actual online simulator's control. The sole pending command is one
finite parallel action, exactly like the original accepted-command
register. There is no command history, numeric date, external
stream, or extra work tape. -/
inductive TexHierarchyInternalizedControlMaterial (Q R : Type) (k g : Nat) where
  | working (physical : Q) (virtual : R)
  | accepting (physical : Q) (nextVirtual : R) (command : OriginalPaperParallelAction k (Fin g))
  | halted (verdict : Bool)

/-- Ordinary deterministic physical two-tape controller obtained
by internalizing the virtual transition. The paid report row
generates the next command from its actual pre-report; its command
is accepted in the original next stationary driver row. A virtual
halt is noticed at that actual pre-report and records its verdict.
On non-port rows the old physical control and both writes/moves
are exactly those of the original online controller. -/
def texHierarchyInternalizedTableMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool):
    TexHierarchyOrdinaryTableMaterial 2 (TexHierarchyInternalizedControlMaterial Q R k g) Sym :=
  fun st xs=>match st with
  | .halted b=>⟨.halted b,xs,fun _=>.stay⟩
  | .accepting q next cmd=>⟨.working (P.accept q cmd) next,xs,fun _=>.stay⟩
  | .working q v=>
    let r:=P.workTick q xs none
    match r.reply with
    | none=>⟨.working r.control v,r.write,r.move⟩
    | some report=>
      match answer v with
      | some b=>⟨.halted b,r.write,r.move⟩
      | none=>
        let next:=V v report
        ⟨.accepting r.control next.state (texHierarchyOrdinaryParallelActionMaterial next),r.write,r.move⟩

def texHierarchyInternalizedAnswerMaterial {Q R : Type} {k g : Nat} :
    TexHierarchyInternalizedControlMaterial Q R k g→Option Bool
  | .halted b=>some b
  | _=>none

/-- A quiet original work instruction becomes exactly one ordinary
work row of the same physical writes, moves and old control. -/
theorem texHierarchyInternalizedQuietRowMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (q : Q) (v : R) (xs : Fin 2→Sym)
    (quiet : (P.workTick q xs none).reply=none):
    let raw:=P.workTick q xs none
    texHierarchyInternalizedTableMaterial P V answer (.working q v) xs=
      ⟨.working raw.control v,raw.write,raw.move⟩ :=by
  intro raw
  simp only [texHierarchyInternalizedTableMaterial,quiet,raw]

/-- The actual original pre-report supplies the only virtual scanned
symbols here. The finite ordinary source transition uses exactly
that report, retaining its next control and its own single command.
No oracle about future input or simulator tape state is used. -/
theorem texHierarchyInternalizedReportRowMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (q : Q) (v : R) (xs : Fin 2→Sym) (report : Fin k→Fin g)
    (emitted : (P.workTick q xs none).reply=some report) (notHalted : answer v=none):
    let raw:=P.workTick q xs none
    let next:=V v report
    texHierarchyInternalizedTableMaterial P V answer (.working q v) xs=
      ⟨.accepting raw.control next.state (texHierarchyOrdinaryParallelActionMaterial next),raw.write,raw.move⟩ :=by
  intro raw next
  simp only [texHierarchyInternalizedTableMaterial,emitted,notHalted,raw,next]

/-- At the original reported finite virtual halt, the ordinary
compiled machine stops with precisely the source verdict. This
producing report instruction retains the old physical writes/moves. -/
theorem texHierarchyInternalizedHaltRowMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (q : Q) (v : R) (xs : Fin 2→Sym) (report : Fin k→Fin g) (b : Bool)
    (emitted : (P.workTick q xs none).reply=some report) (halted : answer v=some b):
    let raw:=P.workTick q xs none
    texHierarchyInternalizedTableMaterial P V answer (.working q v) xs=
      ⟨.halted b,raw.write,raw.move⟩ :=by
  intro raw
  simp only [texHierarchyInternalizedTableMaterial,emitted,halted,raw]

/-- The internal pending command costs exactly the original input
acceptance instruction: an echo of both scanned physical work
symbols and stationary heads, accepting the same finite command.
A separate input tape is not needed. -/
theorem texHierarchyInternalizedAcceptRowMaterial {Q R Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (q : Q) (v : R) (xs : Fin 2→Sym) (cmd : OriginalPaperParallelAction k (Fin g)):
    let old:=(originalPaperPreDriver P).transition (.inputReady q) none (some cmd) xs none
    let row:=texHierarchyInternalizedTableMaterial P V answer (.accepting q v cmd) xs
    old.work.control=.working (P.accept q cmd) ∧
    row.state=.working (P.accept q cmd) v ∧ row.write=old.work.write ∧ row.move=old.work.move:=by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- On any selected actual epoch split P, original work requests no
coin. Its internalized ordinary row, regardless of quiet/report/halt
control routing, carries exactly the same two physical writes and
moves as that actual pre-driver work instruction. -/
theorem texHierarchySelectedInternalizedPhysicalRowMaterial {q a b k g : Nat} {R : Type}
    (S : Table q a b) (zero returned : Fin q) (launch : Fin (10*b^5+1))
    (high : Fin a→Bool) (blank : Fin g) (read : Fin b→Fin k→Fin g)
    (put : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (V : TexHierarchyOrdinaryTableMaterial k R (Fin g)) (answer : R→Option Bool)
    (physical : TexUnitSplitControl q (10*b^5+1) 1 k g) (v : R)
    (xs : Fin 2→TexTwoTapeOriginalWord a b):
    let P:=texUnitSplitOriginalProgram S zero returned launch high (texActualEpochFixedUnitBankMaterial blank read put)
    let D:=originalPaperPreDriver P
    let old:=D.transition (.working physical) none none xs none
    let row:=texHierarchyInternalizedTableMaterial P V answer (.working physical v) xs
    D.firstRequest (.working physical) none xs=.neither ∧ row.write=old.work.write ∧ row.move=old.work.move :=by
  intro P D old row
  have noCoin : P.asks physical xs=false:=
    texActualSelectedFixedSplitProgramNeverAsksCoinMaterial S zero returned launch high blank read put physical xs
  constructor
  · change originalPaperPortCoinRequest (P.asks physical xs)=.neither
    exact congrArg originalPaperPortCoinRequest noCoin
  · cases report : (P.workTick physical xs none).reply with
    | none=>
      rw [show row=⟨.working (P.workTick physical xs none).control v,
          (P.workTick physical xs none).write,(P.workTick physical xs none).move⟩ from
          texHierarchyInternalizedQuietRowMaterial P V answer physical v xs report]
      exact ⟨rfl,rfl⟩
    | some r=>
      cases halted : answer v with
      | none=>
        rw [show row=⟨.accepting (P.workTick physical xs none).control (V v r).state
          (texHierarchyOrdinaryParallelActionMaterial (V v r)),(P.workTick physical xs none).write,(P.workTick physical xs none).move⟩ from
          texHierarchyInternalizedReportRowMaterial P V answer physical v xs r report halted]
        exact ⟨rfl,rfl⟩
      | some b=>
        rw [show row=⟨.halted b,(P.workTick physical xs none).write,(P.workTick physical xs none).move⟩ from
          texHierarchyInternalizedHaltRowMaterial P V answer physical v xs r b report halted]
        exact ⟨rfl,rfl⟩

end TwoTapes.Physical.Preparation
