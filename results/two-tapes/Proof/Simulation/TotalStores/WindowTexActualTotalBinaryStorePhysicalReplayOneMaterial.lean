module
public import WindowTexActualTotalBinaryStorePhysicalReplayCoreMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- Each actual deterministic reference tick has a corresponding
actual total-store tick, on the same physical tape and heads. Any
printed answer is from the one held command and its attained first
pre-report, not from a future action or a separately elected state. -/
theorem texActualTotalStorePhysicalReplayOneMaterial {p k:Nat}{Q Sym:Type}
    (program:OriginalPaperPreWorkProgram p k Q Sym (Fin 3))(blank:Fin 3)
    (commands:Nat→StoreTuple k)(report:Nat→Fin k→Fin 3)(coins:CoinTable)
    (deterministic:∀ q xs,program.asks q xs=false)
    {raw rawNext:TexActualTotalStoreRawStateMaterial p k Q Sym}
    {store:TexActualTotalStorePhysicalStateMaterial p k Q Sym}
    {row:TrailingReport p (OriginalPaperParallelAction k (Fin 3)) (Fin k→Fin 3)}
    (link:TexActualTotalStorePhysicalLinkMaterial blank commands report raw store)
    (actual:trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins raw=some (rawNext,row))
    (known:∀ scan,row.reply=some scan→scan=report raw.work.header.ordinal):
    ∃ storeNext out,
      trailingStep (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins store=some (storeNext,out) ∧
      TexActualTotalStorePhysicalLinkMaterial blank commands report rawNext storeNext ∧
      (∀ answer,out.reply=some answer→answer=texActualTotalStoreReplyMaterial blank (commands store.work.header.ordinal) (report (2*store.work.header.ordinal))) := by
  cases link with
  | boot q heads tape rl sl =>
    let r:=texActualTotalStoreRawCfgMaterial (.working q) heads tape 0 0 rl
    let w:=texActualTotalStorePhysicalCfgMaterial (.boot q) heads tape 0 sl
    change trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=some (rawNext,row) at actual
    cases scan:scannedSymbols r.work with
    | none=>simp [trailingStep,scan] at actual
    | some xs=>
      have scanW:scannedSymbols w.work=some xs:=scan
      have sr:collectTrailingSample (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r xs=some ⟨none,none⟩:=by
        simp [collectTrailingSample,r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,originalPaperPortCoinRequest,deterministic]
      have sw:collectTrailingSample (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w xs=some ⟨none,none⟩:=by
        simp [collectTrailingSample,w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,originalPaperPortCoinRequest,deterministic]
      have rawTick:=texActualTotalStoreNoCoinStepMaterial (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r xs none scan sr
      have storeTick:=texActualTotalStoreNoCoinStepMaterial (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w xs none scanW sw
      let a:=program.workTick q xs none
      let nh:=fun i=>heads i+(a.move i).offset
      let nt:=fun c=>if c.2=heads c.1 then some (a.write c.1) else tape c
      cases h:a.reply with
      | none=>
        change (program.workTick q xs none).reply=none at h
        have re:trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=
            some (texActualTotalStoreRawCfgMaterial (.working a.control) nh nt 0 0 rl,⟨0,heads,0,none,none,none⟩):=by
          simpa [r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,originalPaperPreWorkLift,a,h,nh,nt] using rawTick
        have se:trailingStep (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w=
            some (texActualTotalStorePhysicalCfgMaterial (.boot a.control) nh nt 0 sl,⟨0,heads,0,none,none,none⟩):=by
          simpa [w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,texActualTotalStoreBootLiftMaterial,a,h,nh,nt] using storeTick
        have pairEq:=Option.some.inj (actual.symm.trans re)
        have rawEq:=(Prod.mk.inj pairEq).1
        refine ⟨_,_,se,?_,?_⟩
        · rw [rawEq]
          exact TexActualTotalStorePhysicalLinkMaterial.boot a.control nh nt rl sl
        · intro bit impossible
          cases impossible
      | some seen=>
        change (program.workTick q xs none).reply=some seen at h
        have re:trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=
            some (texActualTotalStoreRawCfgMaterial (.inputReady a.control) nh nt 1 0 rl,⟨0,heads,0,none,none,some seen⟩):=by
          simpa [r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,originalPaperPreWorkLift,a,h,nh,nt] using rawTick
        have se:trailingStep (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w=
            some (texActualTotalStorePhysicalCfgMaterial (.inputReady a.control seen) nh nt 0 sl,⟨0,heads,0,none,none,none⟩):=by
          simpa [w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,texActualTotalStoreBootLiftMaterial,a,h,nh,nt] using storeTick
        have pairEq:=Option.some.inj (actual.symm.trans re)
        have rawEq:=(Prod.mk.inj pairEq).1
        have rowEq:=(Prod.mk.inj pairEq).2
        have seenEq:seen=report 0:=known seen (by rw [rowEq])
        refine ⟨_,_,se,?_,?_⟩
        · rw [rawEq,seenEq]
          exact TexActualTotalStorePhysicalLinkMaterial.ready 0 a.control nh nt rl sl
        · intro bit answerEq
          cases answerEq
  | first n q heads tape rl sl =>
    let r:=texActualTotalStoreRawCfgMaterial (.working q) heads tape (2*n+1) (2*n+1) rl
    let w:=texActualTotalStorePhysicalCfgMaterial (.firstWork q (commands n) (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n)))) heads tape n sl
    change trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=some (rawNext,row) at actual
    cases scan:scannedSymbols r.work with
    | none=>simp [trailingStep,scan] at actual
    | some xs=>
      have scanW:scannedSymbols w.work=some xs:=scan
      have sr:collectTrailingSample (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r xs=some ⟨none,none⟩:=by
        simp [collectTrailingSample,r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,originalPaperPortCoinRequest,deterministic]
      have sw:collectTrailingSample (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w xs=some ⟨none,none⟩:=by
        simp [collectTrailingSample,w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,originalPaperPortCoinRequest,deterministic]
      have rawTick:=texActualTotalStoreNoCoinStepMaterial (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r xs none scan sr
      have storeTick:=texActualTotalStoreNoCoinStepMaterial (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w xs none scanW sw
      let a:=program.workTick q xs none
      let nh:=fun i=>heads i+(a.move i).offset
      let nt:=fun c=>if c.2=heads c.1 then some (a.write c.1) else tape c
      cases h:a.reply with
      | none=>
        change (program.workTick q xs none).reply=none at h
        have re:trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=
            some (texActualTotalStoreRawCfgMaterial (.working a.control) nh nt (2*n+1) (2*n+1) rl,⟨(2*n+1),heads,(2*n+1),none,none,none⟩):=by
          simpa [r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,originalPaperPreWorkLift,a,h,nh,nt] using rawTick
        have se:trailingStep (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w=
            some (texActualTotalStorePhysicalCfgMaterial (.firstWork a.control (commands n) (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n)))) nh nt n sl,⟨n,heads,n,none,none,none⟩):=by
          simpa [w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,texActualTotalStoreFirstWorkLiftMaterial,a,h,nh,nt] using storeTick
        have pairEq:=Option.some.inj (actual.symm.trans re)
        have rawEq:=(Prod.mk.inj pairEq).1
        refine ⟨_,_,se,?_,?_⟩
        · rw [rawEq]
          exact TexActualTotalStorePhysicalLinkMaterial.first n a.control nh nt rl sl
        · intro bit impossible
          cases impossible
      | some seen=>
        change (program.workTick q xs none).reply=some seen at h
        have re:trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=
            some (texActualTotalStoreRawCfgMaterial (.inputReady a.control) nh nt (2*n+2) (2*n+1) rl,⟨(2*n+1),heads,(2*n+1),none,none,some seen⟩):=by
          simpa [r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,originalPaperPreWorkLift,a,h,nh,nt] using rawTick
        have se:trailingStep (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w=
            some (texActualTotalStorePhysicalCfgMaterial (.secondReady a.control (commands n) (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n))) seen) nh nt n sl,⟨n,heads,n,none,none,none⟩):=by
          simpa [w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,texActualTotalStoreFirstWorkLiftMaterial,a,h,nh,nt] using storeTick
        have pairEq:=Option.some.inj (actual.symm.trans re)
        have rawEq:=(Prod.mk.inj pairEq).1
        have rowEq:=(Prod.mk.inj pairEq).2
        have seenEq:seen=report (2*n+1):=known seen (by rw [rowEq])
        refine ⟨_,_,se,?_,?_⟩
        · rw [rawEq,seenEq]
          exact TexActualTotalStorePhysicalLinkMaterial.secondReady n a.control nh nt rl sl
        · intro bit answerEq
          cases answerEq
  | second n q heads tape rl sl =>
    let r:=texActualTotalStoreRawCfgMaterial (.working q) heads tape (2*n+2) (2*n+2) rl
    let w:=texActualTotalStorePhysicalCfgMaterial (.secondWork q (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n)))) heads tape n sl
    change trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=some (rawNext,row) at actual
    cases scan:scannedSymbols r.work with
    | none=>simp [trailingStep,scan] at actual
    | some xs=>
      have scanW:scannedSymbols w.work=some xs:=scan
      have sr:collectTrailingSample (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r xs=some ⟨none,none⟩:=by
        simp [collectTrailingSample,r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,originalPaperPortCoinRequest,deterministic]
      have sw:collectTrailingSample (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w xs=some ⟨none,none⟩:=by
        simp [collectTrailingSample,w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,originalPaperPortCoinRequest,deterministic]
      have rawTick:=texActualTotalStoreNoCoinStepMaterial (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r xs none scan sr
      have storeTick:=texActualTotalStoreNoCoinStepMaterial (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w xs none scanW sw
      let a:=program.workTick q xs none
      let nh:=fun i=>heads i+(a.move i).offset
      let nt:=fun c=>if c.2=heads c.1 then some (a.write c.1) else tape c
      cases h:a.reply with
      | none=>
        change (program.workTick q xs none).reply=none at h
        have re:trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=
            some (texActualTotalStoreRawCfgMaterial (.working a.control) nh nt (2*n+2) (2*n+2) rl,⟨(2*n+2),heads,(2*n+2),none,none,none⟩):=by
          simpa [r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,originalPaperPreWorkLift,a,h,nh,nt] using rawTick
        have se:trailingStep (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w=
            some (texActualTotalStorePhysicalCfgMaterial (.secondWork a.control (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n)))) nh nt n sl,⟨n,heads,n,none,none,none⟩):=by
          simpa [w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,texActualTotalStoreSecondWorkLiftMaterial,a,h,nh,nt] using storeTick
        have pairEq:=Option.some.inj (actual.symm.trans re)
        have rawEq:=(Prod.mk.inj pairEq).1
        refine ⟨_,_,se,?_,?_⟩
        · rw [rawEq]
          exact TexActualTotalStorePhysicalLinkMaterial.second n a.control nh nt rl sl
        · intro bit impossible
          cases impossible
      | some seen=>
        change (program.workTick q xs none).reply=some seen at h
        have re:trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=
            some (texActualTotalStoreRawCfgMaterial (.inputReady a.control) nh nt (2*(n+1)+1) (2*(n+1)) rl,⟨(2*n+2),heads,(2*n+2),none,none,some seen⟩):=by
          have clockEq:2*(n+1)=2*n+2:=by omega
          simpa [r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,originalPaperPreWorkLift,a,h,nh,nt,clockEq] using rawTick
        have se:trailingStep (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w=
            some (texActualTotalStorePhysicalCfgMaterial (.inputReady a.control seen) nh nt (n+1) sl,⟨n,heads,n,none,none,(some (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n))))⟩):=by
          simpa [w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,texActualTotalStoreSecondWorkLiftMaterial,a,h,nh,nt] using storeTick
        have pairEq:=Option.some.inj (actual.symm.trans re)
        have rawEq:=(Prod.mk.inj pairEq).1
        have rowEq:=(Prod.mk.inj pairEq).2
        have seenEq:seen=report (2*n+2):=known seen (by rw [rowEq])
        refine ⟨_,_,se,?_,?_⟩
        · rw [rawEq,seenEq]
          exact TexActualTotalStorePhysicalLinkMaterial.ready (n+1) a.control nh nt rl sl
        · intro bit answerEq
          exact (Option.some.inj answerEq).symm
  | ready n q heads tape rl sl =>
    let r:=texActualTotalStoreRawCfgMaterial (.inputReady q) heads tape (2*n+1) (2*n) rl
    let w:=texActualTotalStorePhysicalCfgMaterial (.inputReady q (report (2*n))) heads tape n sl
    let ac:=texActualTotalStoreFirstActionMaterial blank (commands n) (report (2*n))
    change trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=some (rawNext,row) at actual
    cases scan:scannedSymbols r.work with
    | none=>simp [trailingStep,scan] at actual
    | some xs=>
      have scanW:scannedSymbols w.work=some xs:=scan
      have guard:(2*n)≤(2*n+1):=by omega
      have selected:texActualTotalStoreFeedbackSourceMaterial blank commands report (2*n)=some ac:=texActualTotalStoreFeedbackEvenMaterial blank commands report n
      have sr:collectTrailingSample (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r xs=some ⟨(some (⟨(2*n),ac⟩ : LatchedInput (OriginalPaperParallelAction k (Fin 3)))),none⟩:=by
        simp [collectTrailingSample,r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,checkedConsult,guard,selected]
      have sw:collectTrailingSample (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w xs=some ⟨(some (⟨n,commands n⟩ : LatchedInput (StoreTuple k))),none⟩:=by simp [collectTrailingSample,w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,checkedConsult]
      have rawTick:=texActualTotalStoreNoCoinStepMaterial (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r xs (some (⟨(2*n),ac⟩ : LatchedInput (OriginalPaperParallelAction k (Fin 3)))) scan sr
      have storeTick:=texActualTotalStoreNoCoinStepMaterial (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w xs (some (⟨n,commands n⟩ : LatchedInput (StoreTuple k))) scanW sw
      let nt:=fun c=>if c.2=heads c.1 then some (xs c.1) else tape c
      have re:trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=
          some (texActualTotalStoreRawCfgMaterial (.working (program.accept q ac)) heads nt (2*n+1) (2*n+1) (some (⟨(2*n),ac⟩ : LatchedInput (OriginalPaperParallelAction k (Fin 3)))),⟨(2*n),heads,(2*n+1),none,(some (⟨(2*n),ac⟩ : LatchedInput (OriginalPaperParallelAction k (Fin 3)))),none⟩):=by
        simpa [r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,nt,Motion.offset] using rawTick
      have se:trailingStep (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w=
          some (texActualTotalStorePhysicalCfgMaterial (.firstWork (program.accept q ac) (commands n) (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n)))) heads nt n (some (⟨n,commands n⟩ : LatchedInput (StoreTuple k))),⟨n,heads,n,none,(some (⟨n,commands n⟩ : LatchedInput (StoreTuple k))),none⟩):=by
        simpa [w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,nt,ac,Motion.offset] using storeTick
      have pairEq:=Option.some.inj (actual.symm.trans re)
      have rawEq:=(Prod.mk.inj pairEq).1
      refine ⟨_,_,se,?_,?_⟩
      · rw [rawEq]
        exact TexActualTotalStorePhysicalLinkMaterial.first n (program.accept q ac) heads nt (some (⟨(2*n),ac⟩ : LatchedInput (OriginalPaperParallelAction k (Fin 3)))) (some (⟨n,commands n⟩ : LatchedInput (StoreTuple k)))
      · intro bit impossible
        cases impossible
  | secondReady n q heads tape rl sl =>
    let r:=texActualTotalStoreRawCfgMaterial (.inputReady q) heads tape (2*n+2) (2*n+1) rl
    let w:=texActualTotalStorePhysicalCfgMaterial (.secondReady q (commands n) (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n))) (report (2*n+1))) heads tape n sl
    let ac:=texActualTotalStoreSecondActionMaterial blank (commands n) (report (2*n+1))
    change trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=some (rawNext,row) at actual
    cases scan:scannedSymbols r.work with
    | none=>simp [trailingStep,scan] at actual
    | some xs=>
      have scanW:scannedSymbols w.work=some xs:=scan
      have guard:(2*n+1)≤(2*n+2):=by omega
      have selected:texActualTotalStoreFeedbackSourceMaterial blank commands report (2*n+1)=some ac:=texActualTotalStoreFeedbackOddMaterial blank commands report n
      have sr:collectTrailingSample (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r xs=some ⟨(some (⟨(2*n+1),ac⟩ : LatchedInput (OriginalPaperParallelAction k (Fin 3)))),none⟩:=by
        simp [collectTrailingSample,r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,checkedConsult,guard,selected]
      have sw:collectTrailingSample (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w xs=some ⟨none,none⟩:=by simp [collectTrailingSample,w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial]
      have rawTick:=texActualTotalStoreNoCoinStepMaterial (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r xs (some (⟨(2*n+1),ac⟩ : LatchedInput (OriginalPaperParallelAction k (Fin 3)))) scan sr
      have storeTick:=texActualTotalStoreNoCoinStepMaterial (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w xs none scanW sw
      let nt:=fun c=>if c.2=heads c.1 then some (xs c.1) else tape c
      have re:trailingStep (originalPaperPreDriver program) (texActualTotalStoreFeedbackSourceMaterial blank commands report) coins r=
          some (texActualTotalStoreRawCfgMaterial (.working (program.accept q ac)) heads nt (2*n+2) (2*n+2) (some (⟨(2*n+1),ac⟩ : LatchedInput (OriginalPaperParallelAction k (Fin 3)))),⟨(2*n+1),heads,(2*n+2),none,(some (⟨(2*n+1),ac⟩ : LatchedInput (OriginalPaperParallelAction k (Fin 3)))),none⟩):=by
        simpa [r,texActualTotalStoreRawCfgMaterial,originalPaperPreDriver,nt,Motion.offset] using rawTick
      have se:trailingStep (texActualTotalStorePhysicalPortMaterial program blank) (fun n=>some (commands n)) coins w=
          some (texActualTotalStorePhysicalCfgMaterial (.secondWork (program.accept q ac) (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n)))) heads nt n sl,⟨n,heads,n,none,none,none⟩):=by
        simpa [w,texActualTotalStorePhysicalCfgMaterial,texActualTotalStorePhysicalPortMaterial,nt,ac,Motion.offset] using storeTick
      have pairEq:=Option.some.inj (actual.symm.trans re)
      have rawEq:=(Prod.mk.inj pairEq).1
      refine ⟨_,_,se,?_,?_⟩
      · rw [rawEq]
        exact TexActualTotalStorePhysicalLinkMaterial.second n (program.accept q ac) heads nt (some (⟨(2*n+1),ac⟩ : LatchedInput (OriginalPaperParallelAction k (Fin 3)))) sl
      · intro bit impossible
        cases impossible

end TwoTapes.Physical.Preparation
