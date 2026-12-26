module
public import SharpSparseBases.AlgorithmMachineTwoDirectRawTape
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefresh

/-! End-to-end actual unit-cost direct finite-50 source program, from
literal original unary-ranked table and dimensions. No supplied
candidate, score, width, mask, template, or rearm hypothesis. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRawProgram
open Turing Turing.TM2to1 CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoDirectRoundRefresh (keep template template_independent scratch_blank refresh_exact initial_template_eq)
open TwoDirectRawDataAlias (hostWords)
open TwoSampleRowSource TwoDirectFeedback
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 1000000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
variable {N C:ℕ}
theorem fill_verified (T:TwoTable N C N) (x:Fin N):fillCorrect T x:=by
  apply fillCorrect_of_scratch T x
  · intro j hk
    exact template_independent false T Finset.univ x (TwoPivotWidthSource.width N C) emptyGridBox emptyGridBox false j hk
  · intro j hk hq ho
    exact scratch_blank T ∅ x (TwoPivotWidthSource.width N C) j hk hq ho
theorem rearm_verified (T:TwoTable N C N) (x:Fin N):
    TwoDirectOuter.rearmCorrect keep (template T x (TwoPivotWidthSource.width N C)) T x (TwoPivotWidthSource.width N C):=
  fun side S cur old valid best=>refresh_exact side T S x (TwoPivotWidthSource.width N C) cur old valid best
theorem actual (T:TwoTable N C N) (x:Fin N):
    let X:=N+C
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    ∃ n≤TwoDirectRawClockBounds.clockP X,∃ z:Cfg,
      Ticks (TM2.step machine) n (input tab N C x.val) z ∧
      z.l=none ∧ z.var=none ∧ z.stk bestKey=Recount.sourceRow (order N) (directTwoProgram T x Finset.univ):=
  actual_conditional T x (fill_verified T x) (rearm_verified T x) (initial_template_eq T x (TwoPivotWidthSource.width N C))
theorem encoded_source_one_tape (T:TwoTable N C N) (x:Fin N):
    let X:=N+C
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    ∃ out:Cfg,∃ z:TapeCfg Alphabet Phase Register,∃ t≤TwoDirectRawClockBounds.ordinaryClock X,
      TrCfg out z ∧ out.l=none ∧ out.var=none ∧
      out.stk bestKey=Recount.sourceRow (order N) (directTwoProgram T x Finset.univ) ∧
      Ticks (TM1.step (tr machine)) t (packedTape (TwoDirectRawClockBounds.inputP X) (input tab N C x.val)) z:=
  encoded_source_one_tape_conditional T x (fill_verified T x) (rearm_verified T x) (initial_template_eq T x (TwoPivotWidthSource.width N C))
end
end SharpSparseBases.Algorithm.Binary.TwoDirectRawProgram
