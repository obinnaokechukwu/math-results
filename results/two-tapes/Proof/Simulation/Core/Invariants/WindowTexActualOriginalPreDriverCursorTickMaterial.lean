module
public import WindowTexUnitOriginalPortTwoPaidTicks
public import TrailingInputReportClock
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

private theorem texOriginalWorkCollectNoConsult
    {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (xs : Fin 2 → Sym) (q : Q) (mode : s.work.header.control=.working q)
    (sample : TrailingSample (OriginalPaperParallelAction k (Fin g)))
    (collected : collectTrailingSample (originalPaperPreDriver P) source coins s xs=some sample) :
    sample.fresh=none := by
  cases ask : P.asks q xs
  · have exactSample : some ⟨none,none⟩=some sample := by
      simpa [collectTrailingSample,originalPaperPreDriver,mode,originalPaperPortCoinRequest,ask] using collected
    exact (congrArg TrailingSample.fresh (Option.some.inj exactSample)).symm
  · have exactSample : some ⟨none,some (coins s.work.header.ordinal s.work.header.nextCoin)⟩=some sample := by
      simpa [collectTrailingSample,originalPaperPreDriver,mode,originalPaperPortCoinRequest,ask] using collected
    exact (congrArg TrailingSample.fresh (Option.some.inj exactSample)).symm

theorem texOriginalActualPreDriverCursorAtTick {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s y : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (row : TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g))
    (actual : trailingStep (originalPaperPreDriver P) source coins s=some (y,row)) :
    y.cursor=s.cursor+(if row.consulted.isSome then 1 else 0) := by
  cases scanned : scannedSymbols s.work with
  | none => simp [trailingStep,scanned] at actual
  | some xs =>
    cases picked : collectTrailingSample (originalPaperPreDriver P) source coins s xs with
    | none => simp [trailingStep,scanned,picked] at actual
    | some sample =>
      let h := s.work.header
      let action := (originalPaperPreDriver P).transition h.control (s.latch.map (fun x=>x.symbol))
        (sample.fresh.map (fun x=>x.symbol)) xs sample.coin
      have advanceFlag : action.moveInputRight=sample.fresh.isSome := by
        cases phase : s.work.header.control with
        | working q =>
          have no := texOriginalWorkCollectNoConsult P source coins s xs q phase sample picked
          have mode : h.control=.working q := phase
          simp [action,mode,originalPaperPreDriver,originalPaperPreWorkLift,no]
        | inputReady q =>
          have mode : h.control=.inputReady q := phase
          cases got : sample.fresh <;> simp [action,mode,originalPaperPreDriver,got]
      have selected : (if action.moveInputRight then s.cursor+1 else s.cursor)=y.cursor ∧
          sample.fresh=row.consulted := by
        have concrete := actual
        unfold trailingStep at concrete
        rw [scanned] at concrete
        simp only [Option.bind_eq_bind,Option.bind] at concrete
        rw [picked] at concrete
        simp only [pure] at concrete
        have pair := Option.some.inj concrete
        exact ⟨congrArg (fun z=>z.1.cursor) pair,congrArg (fun z=>z.2.consulted) pair⟩
      rw [←selected.1,←selected.2,advanceFlag]
      cases sample.fresh <;> simp

end TwoTapes.Physical.Preparation
