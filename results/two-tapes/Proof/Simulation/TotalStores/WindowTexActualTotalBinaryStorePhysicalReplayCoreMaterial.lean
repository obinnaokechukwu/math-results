module
public import WindowTexActualTotalBinaryStorePhysicalPortRowsMaterial
public import WindowTexActualTotalBinaryStoreWordChronologyMaterial
public import WindowTexUnitOriginalPortTwoPaidTicks
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

def texActualTotalStoreExpectedReportMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)(date:Nat):Fin k→Fin 3 :=
  let n:=date/2
  let v:=texActualTotalStoreStageMaterial blank commands n
  let first:=texActualTotalStoreFirstActionMaterial blank (commands n) (texActualVirtualPreReport v)
  if date%2=0 then texActualVirtualPreReport v else texActualVirtualPreReport (texActualVirtualRound v first)

def texActualTotalStoreFeedbackSourceMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)
    (report:Nat→Fin k→Fin 3):CommandSchedule (OriginalPaperParallelAction k (Fin 3)) :=
  fun date=>if date%2=0 then some (texActualTotalStoreFirstActionMaterial blank (commands (date/2)) (report date))
    else some (texActualTotalStoreSecondActionMaterial blank (commands (date/2)) (report date))

theorem texActualTotalStoreExpectedFeedbackMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k):
    texActualTotalStoreFeedbackSourceMaterial blank commands (texActualTotalStoreExpectedReportMaterial blank commands)=
      texActualTotalStoreCompiledSourceMaterial blank commands := by
  funext date
  by_cases h:date%2=0 <;> simp [texActualTotalStoreFeedbackSourceMaterial,texActualTotalStoreExpectedReportMaterial,
    texActualTotalStoreCompiledSourceMaterial,h]

theorem texActualTotalStoreFeedbackEvenMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)
    (report:Nat→Fin k→Fin 3)(n:Nat):
    texActualTotalStoreFeedbackSourceMaterial blank commands report (2*n)=some (texActualTotalStoreFirstActionMaterial blank (commands n) (report (2*n))) := by
  have h:(2*n)%2=0:=by omega
  have d:(2*n)/2=n:=by omega
  simp only [texActualTotalStoreFeedbackSourceMaterial,h,d,ite_true]

theorem texActualTotalStoreFeedbackOddMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)
    (report:Nat→Fin k→Fin 3)(n:Nat):
    texActualTotalStoreFeedbackSourceMaterial blank commands report (2*n+1)=some (texActualTotalStoreSecondActionMaterial blank (commands n) (report (2*n+1))) := by
  have h:(2*n+1)%2≠0:=by omega
  have d:(2*n+1)/2=n:=by omega
  simp only [texActualTotalStoreFeedbackSourceMaterial,d,ite_eq_right h]

abbrev TexActualTotalStoreRawStateMaterial (p k:Nat)(Q Sym:Type):=
  TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin 3))

abbrev TexActualTotalStorePhysicalStateMaterial (p k:Nat)(Q Sym:Type):=
  TrailingState p (TexActualTotalStorePortPhaseMaterial Q k) Sym (StoreTuple k)

def texActualTotalStoreRawCfgMaterial {p k:Nat}{Q Sym:Type}
    (control:OriginalPaperPreDriverPhase Q)(heads:Fin p→Int)(tape:TapeView p Sym)(ordinal cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin 3)))):TexActualTotalStoreRawStateMaterial p k Q Sym :=
  ⟨⟨⟨control,heads,ordinal,0⟩,tape⟩,cursor,latch⟩

def texActualTotalStorePhysicalCfgMaterial {p k:Nat}{Q Sym:Type}
    (control:TexActualTotalStorePortPhaseMaterial Q k)(heads:Fin p→Int)(tape:TapeView p Sym)(ordinal:Nat)
    (latch:Option (LatchedInput (StoreTuple k))):TexActualTotalStorePhysicalStateMaterial p k Q Sym :=
  ⟨⟨⟨control,heads,ordinal,0⟩,tape⟩,ordinal,latch⟩

/-- The exact shared physical tape/heads at each raw phase. The report
function is proof-side chronology only; no report date or logical
workspace is in the actual finite store port control. -/
inductive TexActualTotalStorePhysicalLinkMaterial {p k:Nat}{Q Sym:Type}
    (blank:Fin 3)(commands:Nat→StoreTuple k)(report:Nat→Fin k→Fin 3):
    TexActualTotalStoreRawStateMaterial p k Q Sym→TexActualTotalStorePhysicalStateMaterial p k Q Sym→Prop where
  | boot (q:Q)(heads:Fin p→Int)(tape:TapeView p Sym)
      (rawLatch:Option (LatchedInput (OriginalPaperParallelAction k (Fin 3))))(storeLatch:Option (LatchedInput (StoreTuple k))):
      TexActualTotalStorePhysicalLinkMaterial blank commands report
        (texActualTotalStoreRawCfgMaterial (.working q) heads tape 0 0 rawLatch)
        (texActualTotalStorePhysicalCfgMaterial (.boot q) heads tape 0 storeLatch)
  | ready (n:Nat)(q:Q)(heads:Fin p→Int)(tape:TapeView p Sym)
      (rawLatch:Option (LatchedInput (OriginalPaperParallelAction k (Fin 3))))(storeLatch:Option (LatchedInput (StoreTuple k))):
      TexActualTotalStorePhysicalLinkMaterial blank commands report
        (texActualTotalStoreRawCfgMaterial (.inputReady q) heads tape (2*n+1) (2*n) rawLatch)
        (texActualTotalStorePhysicalCfgMaterial (.inputReady q (report (2*n))) heads tape n storeLatch)
  | first (n:Nat)(q:Q)(heads:Fin p→Int)(tape:TapeView p Sym)
      (rawLatch:Option (LatchedInput (OriginalPaperParallelAction k (Fin 3))))(storeLatch:Option (LatchedInput (StoreTuple k))):
      TexActualTotalStorePhysicalLinkMaterial blank commands report
        (texActualTotalStoreRawCfgMaterial (.working q) heads tape (2*n+1) (2*n+1) rawLatch)
        (texActualTotalStorePhysicalCfgMaterial (.firstWork q (commands n) (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n)))) heads tape n storeLatch)
  | secondReady (n:Nat)(q:Q)(heads:Fin p→Int)(tape:TapeView p Sym)
      (rawLatch:Option (LatchedInput (OriginalPaperParallelAction k (Fin 3))))(storeLatch:Option (LatchedInput (StoreTuple k))):
      TexActualTotalStorePhysicalLinkMaterial blank commands report
        (texActualTotalStoreRawCfgMaterial (.inputReady q) heads tape (2*n+2) (2*n+1) rawLatch)
        (texActualTotalStorePhysicalCfgMaterial (.secondReady q (commands n) (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n))) (report (2*n+1))) heads tape n storeLatch)
  | second (n:Nat)(q:Q)(heads:Fin p→Int)(tape:TapeView p Sym)
      (rawLatch:Option (LatchedInput (OriginalPaperParallelAction k (Fin 3))))(storeLatch:Option (LatchedInput (StoreTuple k))):
      TexActualTotalStorePhysicalLinkMaterial blank commands report
        (texActualTotalStoreRawCfgMaterial (.working q) heads tape (2*n+2) (2*n+2) rawLatch)
        (texActualTotalStorePhysicalCfgMaterial (.secondWork q (texActualTotalStoreReplyMaterial blank (commands n) (report (2*n)))) heads tape n storeLatch)

theorem texActualTotalStorePhysicalLinkScansMaterial {p k:Nat}{Q Sym:Type}
    {blank:Fin 3}{commands:Nat→StoreTuple k}{report:Nat→Fin k→Fin 3}
    {raw:TexActualTotalStoreRawStateMaterial p k Q Sym}{store:TexActualTotalStorePhysicalStateMaterial p k Q Sym}
    (link:TexActualTotalStorePhysicalLinkMaterial blank commands report raw store):
    scannedSymbols raw.work=scannedSymbols store.work := by
  cases link <;> rfl

/-- Selection of a no-coin sample gives its actual work tick, with the
same physical tape update, exact input consultation and report. -/
theorem texActualTotalStoreNoCoinStepMaterial {p:Nat}{Q Cmd Sym Reply:Type}
    (M:TrailingMachine p Q Cmd Sym Reply)(source:CommandSchedule Cmd)(coins:CoinTable)
    (s:TrailingState p Q Sym Cmd)(xs:Fin p→Sym)(fresh:Option (LatchedInput Cmd))
    (scan:scannedSymbols s.work=some xs)
    (sample:collectTrailingSample M source coins s xs=some ⟨fresh,none⟩):
    let h:=s.work.header
    let a:=M.transition h.control (s.latch.map (fun x=>x.symbol)) (fresh.map (fun x=>x.symbol)) xs none
    let next:TrailingState p Q Sym Cmd:=
      ⟨⟨⟨a.work.control,fun i=>h.heads i+(a.work.move i).offset,
        (if a.work.reply.isSome then h.ordinal+1 else h.ordinal),
        (if a.work.reply.isSome then 0 else h.nextCoin)⟩,
        fun c=>if c.2=h.heads c.1 then some (a.work.write c.1) else s.work.tape c⟩,
        (if a.moveInputRight then s.cursor+1 else s.cursor),
        (match fresh with | none=>s.latch | some seen=>some seen)⟩
    trailingStep M source coins s=some (next,⟨s.cursor,h.heads,h.ordinal,none,fresh,a.work.reply⟩) := by
  intro h a next
  cases fresh <;> simp [trailingStep,scan,sample,advance,h,a,next]

end TwoTapes.Physical.Preparation
