module
public import WindowTexActualEpochFixedUnitBankMaterial
public import WindowTexUnitOriginalPortTwoPaidTicks

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The literal chosen fixed unit bank requests no random input, even
on unreachable control/word combinations. This is a property of the
actual finite program and not an assumption about a successful run. -/
theorem texActualEpochFixedUnitBankNeverAsksCoinMaterial {a b k g : Nat}
    (blank : Fin g) (read : Fin b→Fin k→Fin g)
    (put : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (st : TexUnitMountedControl (10*b^5+1) 1 k g)
    (xs : Fin 2→TexTwoTapeOriginalWord a b) :
    (texActualEpochFixedUnitBankMaterial blank read put).asks st xs=false :=by
  rcases st with reader|port
  · rfl
  · cases port <;> rfl

/-- Every word/control row of the selected physical split program
has false coin request. The fixed old table may be any completed
actual physical bank factory; no future execution is presumed. -/
theorem texActualSelectedFixedSplitProgramNeverAsksCoinMaterial {q a b k g : Nat}
    (S : Table q a b) (zero returned : Fin q) (launch : Fin (10*b^5+1))
    (high : Fin a→Bool) (blank : Fin g) (read : Fin b→Fin k→Fin g)
    (put : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (st : TexUnitSplitControl q (10*b^5+1) 1 k g)
    (xs : Fin 2→TexTwoTapeOriginalWord a b) :
    (texUnitSplitOriginalProgram S zero returned launch high
      (texActualEpochFixedUnitBankMaterial blank read put)).asks st xs=false :=by
  rcases st with physical|unit
  · rfl
  · exact texActualEpochFixedUnitBankNeverAsksCoinMaterial blank read put unit xs

/-- For the actual original staged pre-driver of the selected fixed
split program, the paid physical step is independent of every coin
table, including non-attained configurations and source failure. -/
theorem texActualSelectedFixedProgramStepCoinIndependentMaterial {q a b k g : Nat}
    (S : Table q a b) (zero returned : Fin q) (launch : Fin (10*b^5+1))
    (high : Fin a→Bool) (blank : Fin g) (read : Fin b→Fin k→Fin g)
    (put : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins other : CoinTable)
    (current : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q (10*b^5+1) 1 k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high (texActualEpochFixedUnitBankMaterial blank read put)
    trailingStep (originalPaperPreDriver P) source coins current=
      trailingStep (originalPaperPreDriver P) source other current :=by
  intro P
  have noCoin (st : TexUnitSplitControl q (10*b^5+1) 1 k g) (xs : Fin 2→TexTwoTapeOriginalWord a b) :
      P.asks st xs=false:=
    texActualSelectedFixedSplitProgramNeverAsksCoinMaterial S zero returned launch high blank read put st xs
  have sameSample (xs : Fin 2→TexTwoTapeOriginalWord a b) :
      collectTrailingSample (originalPaperPreDriver P) source coins current xs=
        collectTrailingSample (originalPaperPreDriver P) source other current xs :=by
    cases mode : current.work.header.control with
    | working st => simp [collectTrailingSample,originalPaperPreDriver,mode,originalPaperPortCoinRequest,noCoin]
    | inputReady st => simp [collectTrailingSample,originalPaperPreDriver,mode]
  cases scan : scannedSymbols current.work with
  | none => simp [trailingStep,scan]
  | some xs => simp [trailingStep,scan,sameSample xs]

/-- The literal fixed split program therefore has one paid physical
transcript (or one failure) for each fixed source and initial state,
independently of the unused private coin table. -/
theorem texActualSelectedFixedProgramWorkCoinIndependentMaterial {q a b k g : Nat}
    (S : Table q a b) (zero returned : Fin q) (launch : Fin (10*b^5+1))
    (high : Fin a→Bool) (blank : Fin g) (read : Fin b→Fin k→Fin g)
    (put : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins other : CoinTable)
    (paid : Nat)
    (current : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q (10*b^5+1) 1 k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high (texActualEpochFixedUnitBankMaterial blank read put)
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid current=
      texUnitOriginalRunWork (originalPaperPreDriver P) source other paid current :=by
  intro P
  have stepEq (x : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q (10*b^5+1) 1 k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))) :
      trailingStep (originalPaperPreDriver P) source coins x=
        trailingStep (originalPaperPreDriver P) source other x :=
    texActualSelectedFixedProgramStepCoinIndependentMaterial S zero returned launch high blank read put source coins other x
  induction paid generalizing current with
  | zero => rfl
  | succ paid ih =>
    simp only [texUnitOriginalRunWork,stepEq,ih]

end TwoTapes.Physical.Preparation
