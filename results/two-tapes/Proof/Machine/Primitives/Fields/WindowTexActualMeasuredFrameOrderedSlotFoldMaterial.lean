module
public import WindowTexActualFixedProgramMeasuredFrameSlotMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Fold the actual ordered slots on the fixed physical program.
Each local slot receives its own measured parent pre/post clock, the
strict recursive child and two paid caller ticks, the genuine event
word, and its actual all-prefix fence. The total Work, virtual run,
source cursor, report ordinal, event word, and lease are obtained
by literal same-run induction, not supplied as a future whole run.
The construction of each actual local edge and its measured custody
remains the physical induction's responsibility. -/
theorem texActualMeasuredFrameOrderedSlotFoldMaterial
    {k g : Nat} {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (m slots : Nat)
    (phys : Nat→TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (logical : Nat→TexActualVirtualRecordMaterial k g)
    (prePaid childPaid postPaid parentAt childAt : Nat→Nat)
    (rows : Nat→List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (reports : Nat→List (Fin k→Fin g))
    (fence : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g))→Prop)
    (parentZero : parentAt 0=0) (childZero : childAt 0=0)
    (parentStep : ∀ j,j<slots→parentAt (j+1)=parentAt j+prePaid j+2+postPaid j)
    (childStep : ∀ j,j<slots→childAt (j+1)=childAt j+childPaid j)
    (edgeWork : ∀ j,j<slots→texUnitOriginalRunWork (originalPaperPreDriver P) source coins
      (prePaid j+2+postPaid j+childPaid j) (phys j)=some (phys (j+1),rows j))
    (edgeVirtual : ∀ j,j<slots→texActualVirtualRun source m (phys j).cursor (logical j)=some (logical (j+1),reports j))
    (edgeEvents : ∀ j,j<slots→texActualExpectedEvents source (phys j).cursor (reports j)=some (texActualPhysicalEventTrace (rows j)))
    (edgeFence : ∀ j,j<slots→∀ t≤prePaid j+2+postPaid j+childPaid j,∀ z rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (phys j)=some (z,rs)→fence z)
    (originFence : fence (phys 0)) :
    ∀ n≤slots,∃ rs vr,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins (parentAt n+childAt n) (phys 0)=some (phys n,rs) ∧
      texActualVirtualRun source (n*m) (phys 0).cursor (logical 0)=some (logical n,vr) ∧
      texActualExpectedEvents source (phys 0).cursor vr=some (texActualPhysicalEventTrace rs) ∧
      (phys n).cursor=(phys 0).cursor+n*m ∧
      (phys n).work.header.ordinal=(phys 0).work.header.ordinal+n*m ∧
      (∀ t≤parentAt n+childAt n,∀ z runRows,
        texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (phys 0)=some (z,runRows)→fence z) := by
  intro n
  induction n with
  | zero =>
    intro _bound
    have zeroPaid : parentAt 0+childAt 0=0 := by rw [parentZero,childZero]
    refine ⟨[],[],?_,?_,rfl,?_,?_,?_⟩
    · rw [zeroPaid]
      rfl
    · rw [Nat.zero_mul]
      rfl
    · simp only [Nat.zero_mul,Nat.add_zero]
    · simp only [Nat.zero_mul,Nat.add_zero]
    · intro t cap z runRows actual
      have t0 : t=0 := by omega
      subst t
      have same : (phys 0,([] : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))))=(z,runRows) :=
        Option.some.inj actual
      have eq : phys 0=z := congrArg Prod.fst same
      rw [←eq]
      exact originFence
  | succ n ih =>
    intro cap
    have live : n<slots := by omega
    obtain ⟨left,lreports,leftWork,leftRun,leftWord,leftCur,leftOrd,leftFence⟩ := ih (by omega)
    have rightWork := edgeWork n live
    have rightFence := edgeFence n live
    obtain ⟨whole,allFence⟩ := texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P)
      source coins (parentAt n+childAt n) (prePaid n+2+postPaid n+childPaid n)
      (phys 0) (phys n) (phys (n+1)) left (rows n) fence leftWork rightWork leftFence rightFence
    have bill : parentAt (n+1)+childAt (n+1)=(parentAt n+childAt n)+(prePaid n+2+postPaid n+childPaid n) := by
      rw [parentStep n live,childStep n live]
      omega
    rw [←bill] at whole allFence
    have rightRun := edgeVirtual n live
    rw [leftCur] at rightRun
    have joinedRun := texActualVirtualRunJoin source (n*m) m (phys 0).cursor
      (logical 0) (logical n) (logical (n+1)) lreports (reports n) leftRun rightRun
    rw [←Nat.succ_mul] at joinedRun
    have leftLen := (texActualVirtualRunLengthAndHeadEnvelope source (n*m) (phys 0).cursor
      (logical 0) (logical n) lreports leftRun).1
    have rightWord : texActualExpectedEvents source ((phys 0).cursor+lreports.length) (reports n)=
        some (texActualPhysicalEventTrace (rows n)) := by
      rw [leftLen,←leftCur]
      exact edgeEvents n live
    have words := texActualExpectedEventsJoin source (phys 0).cursor lreports (reports n)
      (texActualPhysicalEventTrace left) (texActualPhysicalEventTrace (rows n)) leftWord rightWord
    rw [←texActualPhysicalEventTraceAppend] at words
    have len := (texActualVirtualRunLengthAndHeadEnvelope source ((n+1)*m) (phys 0).cursor
      (logical 0) (logical (n+1)) (lreports++reports n) joinedRun).1
    obtain ⟨inc,rep⟩ := texActualExpectedEventCounts source (phys 0).cursor (lreports++reports n)
      (texActualPhysicalEventTrace (left++rows n)) words
    obtain ⟨cur,ord⟩ := texActualOriginalRunEventClocks P source coins
      (parentAt (n+1)+childAt (n+1)) (phys 0) (phys (n+1)) (left++rows n) whole
    rw [inc,len] at cur
    rw [rep,len] at ord
    exact ⟨left++rows n,lreports++reports n,whole,joinedRun,words,cur,ord,allFence⟩

end TwoTapes.Physical.Preparation
