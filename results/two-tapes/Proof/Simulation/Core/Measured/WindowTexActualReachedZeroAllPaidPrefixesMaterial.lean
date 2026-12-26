module
public import WindowTexActualReachedZeroLaunchPaidMaterial
public import WindowTexActualUnitMountedSplitReadPrefixesMaterial
public import WindowTexActualUnitMountedSplitReportPrefixMaterial
public import WindowTexActualUnitMountedSplitReportAcceptMaterial
public import WindowTexActualUnitMountedSplitWritePrefixesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The literal complete local unit13 chronology, at EVERY paid
clock. Its four physical families are the actual zero launch, five
reads (clock 1+n), pre-consult report (clock 7), and five accepted
command writes (clock 8+n). Every state and row list below is
constructed by the already native prefix computations of this
same fixed split program. No trace existence or unmeasured
intermediate state is assumed. -/
theorem texActualReachedZeroAllPaidPrefixesMaterial
    {q u a b v k g : Nat}
    (T : Table q a b) (zero returned : Fin q) (highA : Fin a→Bool)
    (E : TexUnitRecordState b ≃ Fin u) (symbol : Fin b→Fin k→Fin g)
    (putRecord : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (dummy : TexUnitExternalCommand k g)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (virtualNext : Fin v→OriginalPaperParallelAction k (Fin g)→(Fin 5→Fin b)→Fin v)
    (returnMode : Fin v→Fin u) (c : Configuration q a b) (gate : c.state=zero)
    (high : highA (c.tapeA c.headA)=true)
    (initial : Fin 5→Fin b) (ctrl : Fin v) (cmd : OriginalPaperParallelAction k (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (credit : cursor≤ordinal+1) (fresh : source cursor=some cmd) :
    let launch:=texUnitReadMode E 0 initial
    let base:=texUnitOriginalPreProgramReturn E symbol putRecord old virtualNext returnMode
    let bank:=texUnitMountedPreProgram E symbol putRecord dummy base
    let P:=texUnitSplitOriginalProgram T zero returned launch highA bank
    let seed : Configuration u a b:=⟨launch,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let command:=fun (_ : Fin k→Fin g) j=>((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
    let R:=run (texUnitFiveRecordTable E symbol putRecord command) seed
    let words:=fun i : Fin 5=>c.tapeB (c.headB+Int.ofNat i.val)
    let v':=virtualNext ctrl cmd words
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
    let Report:=TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)
    let start : State:=⟨texTwoTapeOriginalConfig c (.working (.inl (c.state,ctrl))) ordinal coin,cursor,latch⟩
    let readAt:=fun n : Nat=>
      (⟨texTwoTapeOriginalConfig (R n) (.working (if n=5 then .inr (.inr (.reportDue (R n).state ctrl))
        else .inr (.inl ((R n).state,ctrl)))) ordinal coin,cursor,latch⟩ : State)
    let reportAt : State:=⟨texTwoTapeOriginalConfig (R 5) (.inputReady (.inr (.inr (.commandDue (R 5).state ctrl))))
      (ordinal+1) 0,cursor,latch⟩
    let writeAt:=fun n : Nat=>
      (⟨texTwoTapeOriginalConfig (R (5+n)) (.working (if 5+n=10 then .inl (returned,v')
        else .inr (.inr (.writing (R (5+n)).state ctrl cmd)))) (ordinal+1) 0,
        cursor+1,some ⟨cursor,cmd⟩⟩ : State)
    let headReport : Report:=⟨cursor,texTwoTapeOriginalHeads c,ordinal,none,none,none⟩
    let readRows:=fun n : Nat=>(texTwoTapeOriginalQuietReports R cursor ordinal 0 n : List Report)
    let readReport : Report:=⟨cursor,texTwoTapeOriginalHeads (R 5),ordinal,none,none,some (texUnitEnteredReport symbol words)⟩
    let acceptReport : Report:=⟨cursor,texTwoTapeOriginalHeads (R 5),ordinal+1,none,some ⟨cursor,cmd⟩,none⟩
    let writeRows:=fun n : Nat=>(texTwoTapeOriginalQuietReports R (cursor+1) (ordinal+1) 5 n : List Report)
    ∀ t≤13, ∃ z rs, texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) ∧
      ((t=0 ∧ z=start ∧ rs=[]) ∨
       (∃ n≤5,t=1+n ∧ z=readAt n ∧ rs=[headReport]++readRows n) ∨
       (t=7 ∧ z=reportAt ∧ rs=([headReport]++readRows 5)++[readReport]) ∨
       (∃ n≤5,t=8+n ∧ z=writeAt n ∧ rs=(([headReport]++readRows 5)++[readReport,acceptReport])++writeRows n)) := by
  intro launch base bank P seed command R words v' State Report start readAt reportAt writeAt headReport readRows readReport acceptReport writeRows t ht
  have first : texUnitOriginalRunWork (originalPaperPreDriver P) source coins 1 start=
      some (readAt 0,[headReport]) :=
    texUnitActualReachedZeroLaunchPaid T zero returned launch highA bank c gate high ctrl source coins ordinal coin cursor latch
  have reads : ∀ n≤5, texUnitOriginalRunWork (originalPaperPreDriver P) source coins n (readAt 0)=
      some (readAt n,readRows n) := by
    intro n hn
    exact texActualUnitMountedSplitReadPrefixesMaterial T zero returned highA E symbol putRecord dummy old virtualNext returnMode
      seed initial rfl ctrl cmd source coins ordinal coin cursor latch n hn
  have readSix : texUnitOriginalRunWork (originalPaperPreDriver P) source coins 6 start=
      some (readAt 5,[headReport]++readRows 5) :=
    texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins 1 5 start (readAt 0) (readAt 5)
      [headReport] (readRows 5) first (reads 5 (by decide))
  have reportOne : texUnitOriginalRunWork (originalPaperPreDriver P) source coins 1 (readAt 5)=
      some (reportAt,[readReport]) :=
    texActualUnitMountedSplitReportPrefixMaterial T zero returned highA E symbol putRecord dummy old virtualNext returnMode
      seed initial rfl ctrl cmd source coins ordinal coin cursor latch
  have reportTwo : texUnitOriginalRunWork (originalPaperPreDriver P) source coins 2 (readAt 5)=
      some (writeAt 0,[readReport,acceptReport]) :=
    texActualUnitMountedSplitReportAcceptMaterial T zero returned highA E symbol putRecord dummy old virtualNext returnMode
      seed initial rfl ctrl cmd source coins ordinal coin cursor latch credit fresh
  have writes : ∀ n≤5, texUnitOriginalRunWork (originalPaperPreDriver P) source coins n (writeAt 0)=
      some (writeAt n,writeRows n) := by
    intro n hn
    exact texActualUnitMountedSplitWritePrefixesMaterial T zero returned highA E symbol putRecord dummy old virtualNext returnMode
      seed initial rfl ctrl cmd source coins ordinal cursor n hn
  have eight : texUnitOriginalRunWork (originalPaperPreDriver P) source coins 8 start=
      some (writeAt 0,([headReport]++readRows 5)++[readReport,acceptReport]) :=
    texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins 6 2 start (readAt 5) (writeAt 0)
      ([headReport]++readRows 5) [readReport,acceptReport] readSix reportTwo
  by_cases atZero : t=0
  · subst t
    exact ⟨start,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  · by_cases beforeReport : t≤6
    · let n:=t-1
      have hn : n≤5 := by dsimp [n]; omega
      have tn : t=1+n := by dsimp [n]; omega
      have work:=texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins 1 n start (readAt 0) (readAt n)
        [headReport] (readRows n) first (reads n hn)
      exact ⟨readAt n,[headReport]++readRows n,(by rw [tn]; exact work),Or.inr (Or.inl ⟨n,hn,tn,rfl,rfl⟩)⟩
    · by_cases atReport : t=7
      · have work:=texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins 6 1 start (readAt 5) reportAt
          ([headReport]++readRows 5) [readReport] readSix reportOne
        exact ⟨reportAt,([headReport]++readRows 5)++[readReport],(by rw [atReport]; exact work),
          Or.inr (Or.inr (Or.inl ⟨atReport,rfl,rfl⟩))⟩
      · let n:=t-8
        have hn : n≤5 := by dsimp [n]; omega
        have tn : t=8+n := by dsimp [n]; omega
        have work:=texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins 8 n start (writeAt 0) (writeAt n)
          (([headReport]++readRows 5)++[readReport,acceptReport]) (writeRows n) eight (writes n hn)
        exact ⟨writeAt n,(([headReport]++readRows 5)++[readReport,acceptReport])++writeRows n,(by rw [tn]; exact work),
          Or.inr (Or.inr (Or.inr ⟨n,hn,tn,rfl,rfl⟩))⟩

end TwoTapes.Physical.Preparation
