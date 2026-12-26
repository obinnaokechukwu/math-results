module
public import WindowTexUnitOriginalPreDriverReportAccept

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Work clock for a returning unit call. The original repository's
run-to-reply stops at the public report, so it cannot count the
subsequent consultation and five writes as part of this segment. -/
def texUnitOriginalRunWork {p : Nat} {Q Cmd Sym Reply : Type}
    (D : TrailingMachine p Q Cmd Sym Reply)
    (source : TwoTapes.StagedDecoder.CommandSchedule Cmd) (coins : TwoTapes.StagedDecoder.CoinTable) :
    Nat → TrailingState p Q Sym Cmd →
      Option (TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply))
  | 0,s => some (s,[])
  | n+1,s => do
    let (mid,out) ← trailingStep D source coins s
    let (last,tail) ← texUnitOriginalRunWork D source coins n mid
    return (last,out::tail)

theorem texUnitOriginalRunWorkJoin {p : Nat} {Q Cmd Sym Reply : Type}
    (D : TrailingMachine p Q Cmd Sym Reply)
    (source : TwoTapes.StagedDecoder.CommandSchedule Cmd) (coins : TwoTapes.StagedDecoder.CoinTable)
    (m n : Nat) (start mid last : TrailingState p Q Sym Cmd)
    (left right : List (TrailingReport p Cmd Reply))
    (first : texUnitOriginalRunWork D source coins m start=some (mid,left))
    (second : texUnitOriginalRunWork D source coins n mid=some (last,right)) :
    texUnitOriginalRunWork D source coins (m+n) start=some (last,left++right) := by
  induction m generalizing start left with
  | zero =>
    change some (start, [])=some (mid,left) at first
    have eq := Option.some.inj first
    cases eq
    simpa only [Nat.zero_add,List.nil_append] using second
  | succ m ih =>
    cases stepAt : trailingStep D source coins start with
    | none =>
      rw [texUnitOriginalRunWork,stepAt] at first
      contradiction
    | some pair =>
      obtain ⟨next,out⟩ := pair
      cases before : texUnitOriginalRunWork D source coins m next with
      | none =>
        rw [texUnitOriginalRunWork,stepAt] at first
        simp [before] at first
      | some done =>
        obtain ⟨stop,trace⟩ := done
        have listEq : (stop,out::trace)=(mid,left) := by
          apply Option.some.inj
          simpa [texUnitOriginalRunWork,stepAt,before] using first
        cases listEq
        have more := ih next trace before
        rw [Nat.succ_add,texUnitOriginalRunWork,stepAt]
        simp [more]

/-- Actual original-driver report and intake ticks. Source availability
is on this exact original cursor, and prior report credit may not be
borrowed from a future tick. The checked stationary rows preserve
both scanned work tapes and positions. -/
theorem texUnitOriginalPortTwoPaidTicks {p k : Nat} {Q Sym Γ : Type}
    (P : OriginalPaperPreWorkProgram p k Q Sym Γ)
    (source : TwoTapes.StagedDecoder.CommandSchedule (OriginalPaperParallelAction k Γ))
    (coins : TwoTapes.StagedDecoder.CoinTable)
    (s : TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k Γ))
    (reportMode waitMode : Q) (xs : Fin p → Sym) (scan : Fin k → Γ)
    (cmd : OriginalPaperParallelAction k Γ)
    (mode : s.work.header.control=.working reportMode)
    (scanned : TwoTapes.StagedDecoder.scannedSymbols s.work=some xs)
    (seen : ∀ i, s.work.tape (i,s.work.header.heads i)=some (xs i))
    (noCoin : P.asks reportMode xs=false)
    (reportRow : P.workTick reportMode xs none=⟨waitMode,xs,fun _ => .stay,some scan⟩)
    (credit : s.cursor≤s.work.header.ordinal+1)
    (fresh : source s.cursor=some cmd) :
    let D := originalPaperPreDriver P
    let pos := s.cursor
    let ordinal := s.work.header.ordinal
    let heads := s.work.header.heads
    let tape := s.work.tape
    let accepted : TrailingState p (OriginalPaperPreDriverPhase Q) Sym
      (OriginalPaperParallelAction k Γ) :=
      ⟨⟨⟨.working (P.accept waitMode cmd),heads,ordinal+1,0⟩,tape⟩,
        pos+1,some ⟨pos,cmd⟩⟩
    let reportTick : TrailingReport p (OriginalPaperParallelAction k Γ) (Fin k → Γ) :=
      ⟨pos,heads,ordinal,none,none,some scan⟩
    let acceptTick : TrailingReport p (OriginalPaperParallelAction k Γ) (Fin k → Γ) :=
      ⟨pos,heads,ordinal+1,none,some ⟨pos,cmd⟩,none⟩
    texUnitOriginalRunWork D source coins 2 s=some (accepted,[reportTick,acceptTick]) := by
  intro D pos ordinal heads tape accepted reportTick acceptTick
  let mid : TrailingState p (OriginalPaperPreDriverPhase Q) Sym
      (OriginalPaperParallelAction k Γ) :=
    ⟨⟨⟨.inputReady waitMode,heads,ordinal+1,0⟩,tape⟩,pos,s.latch⟩
  have echo : (fun c : TwoTapes.StagedDecoder.Cell p =>
      if c.2=heads c.1 then some (xs c.1) else tape c)=tape := by
    funext c
    by_cases atHead : c.2=heads c.1
    · rw [ite_eq_left atHead]
      rcases c with ⟨i,z⟩
      change z=heads i at atHead
      subst z
      exact (seen i).symm
    · rw [ite_eq_right atHead]
  have fixedHeads : (fun i => heads i+TwoTapes.StagedDecoder.Motion.stay.offset)=heads := by
    funext i
    exact Int.add_zero _
  have stepReport : trailingStep D source coins s=some (mid,reportTick) := by
    unfold trailingStep
    rw [scanned]
    simp [D,collectTrailingSample,originalPaperPreDriver,originalPaperPortCoinRequest,
      originalPaperPreWorkLift,mode,noCoin,reportRow,TwoTapes.StagedDecoder.advance,
      mid,reportTick,pos,ordinal,heads,tape,echo,fixedHeads]
  have sameScan : TwoTapes.StagedDecoder.scannedSymbols mid.work=some xs := scanned
  have stepAccept : trailingStep D source coins mid=some (accepted,acceptTick) := by
    unfold trailingStep
    rw [sameScan]
    simp [D,collectTrailingSample,checkedConsult,originalPaperPreDriver,
      TwoTapes.StagedDecoder.advance,mid,accepted,acceptTick,pos,ordinal,heads,tape,echo,fixedHeads,
      credit,fresh]
  simp [texUnitOriginalRunWork,stepReport,stepAccept]

end TwoTapes.Physical.Preparation
