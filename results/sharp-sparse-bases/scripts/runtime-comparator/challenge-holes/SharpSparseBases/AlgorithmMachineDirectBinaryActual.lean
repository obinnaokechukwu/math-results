module
public import SharpSparseBases.AlgorithmMachineDirectBinaryActualLayout
public import SharpSparseBases.AlgorithmMachineTwoDirectRawProgram
public import SharpSparseBases.AlgorithmMachineTwoDirectCompactClockBounds
public import SharpSparseBases.AlgorithmTwoDirectAsymptotic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectBinaryActual
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm TwoSampleRowSource TwoDirectFeedback
open SampleGroupAttempt
open Filter Topology Real
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
theorem finite_support : ∃S,TM1.Supports (tr machine) S := by sorry

theorem joined_clock_poly :
    ∃ M k:ℕ,∀ S X,X≤2*(S+1)→SingletonTape.ordinaryClock S (DirectBinaryRank.uniformClock S+TwoDirectRawClockBounds.clockP X+1) 9≤M*(S+1)^k:=by
  obtain ⟨C,e,h⟩:=TwoDirectRawClockBounds.compact_clock_poly 2
  have hp:Poly1 (fun S=>SingletonTape.ordinaryClock S (DirectBinaryRank.uniformClock S+C*(S+1)^e+1) 9):=by sample_poly
  obtain ⟨M,k,hM⟩:=hp
  refine ⟨M,k,fun S X hX=>?_⟩
  have hc:=h S X hX
  exact (show SingletonTape.ordinaryClock S (DirectBinaryRank.uniformClock S+TwoDirectRawClockBounds.clockP X+1) 9≤
    SingletonTape.ordinaryClock S (DirectBinaryRank.uniformClock S+C*(S+1)^e+1) 9 by unfold SingletonTape.ordinaryClock;gcongr).trans (hM S)
theorem encoded_compact_polynomial :
    ∃M k:ℕ,∀ {N C:ℕ} (T:TwoTable N C N) (x:Fin N),
    let raw:=DirectBinaryRank.sourceInput T x
    let out:=directTwoProgram T x Finset.univ
    Finset.univ⊆FiniteFifty.pairCover T out.rows out.last ∧
    ∃ s:B→List Bool,∃z:TapeCfg (DirectBinaryJoin.Alphabet (B:=B)) (DirectBinaryJoin.Phase Q) (Option Bool),∃t≤M*(raw.length+1)^k,
      TrCfg (DirectBinaryJoin.wrap none none s) z ∧
      (DirectBinaryJoin.wrap (Q:=Q) none none s).stk outputKey=Recount.sourceRow (TwoDirectFeedback.order N) out ∧
      Ticks (TM1.step (tr machine)) t (packedTape raw.length (DirectBinaryJoin.input raw)) z := by sorry
















theorem encoded_compact_finite_fifty :
    ∃M k:ℕ,∀ {N C:ℕ} (T:TwoTable N C N) (x:Fin N) (_hN:3≤N) (_hC:(C:ℝ)≤sqrt N),
    let raw:=DirectBinaryRank.sourceInput T x
    let out:=directTwoProgram T x Finset.univ
    Finset.univ⊆FiniteFifty.pairCover T out.rows out.last ∧
    (twoCost out:ℝ)≤50*sqrt N*log (log N)/log N ∧
    ∃ s:B→List Bool,∃z:TapeCfg (DirectBinaryJoin.Alphabet (B:=B)) (DirectBinaryJoin.Phase Q) (Option Bool),∃t≤M*(raw.length+1)^k,
      TrCfg (DirectBinaryJoin.wrap none none s) z ∧
      (DirectBinaryJoin.wrap (Q:=Q) none none s).stk outputKey=Recount.sourceRow (TwoDirectFeedback.order N) out ∧
      Ticks (TM1.step (tr machine)) t (packedTape raw.length (DirectBinaryJoin.input raw)) z := by sorry






theorem encoded_compact_asymptotic (N C:ℕ→ℕ) (T:∀n,TwoTable (N n) (C n) (N n))
    (x:∀n,Fin (N n))
    (hN:Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hC:∀ᶠ n in atTop,0<C n)
    (hu:Tendsto (fun n=>primeSparseU 2 (N n) (C n)) atTop atTop)
    (hus:Tendsto (fun n=>primeSparseU 2 (N n) (C n)/log (N n:ℝ)) atTop (𝓝 0)):
    ∃ M k:ℕ,∀ η:ℝ,0<η→∀ᶠ n in atTop,
    let raw:=DirectBinaryRank.sourceInput (T n) (x n)
    let out:=directTwoProgram (T n) (x n) Finset.univ
    Finset.univ⊆FiniteFifty.pairCover (T n) out.rows out.last ∧
    (twoCost out:ℝ)≤(1+η)*sparseScale 2 (N n) (C n) ∧
    ∃ s:B→List Bool,∃z:TapeCfg (DirectBinaryJoin.Alphabet (B:=B)) (DirectBinaryJoin.Phase Q) (Option Bool),∃t≤M*(raw.length+1)^k,
      TrCfg (DirectBinaryJoin.wrap none none s) z ∧
      (DirectBinaryJoin.wrap (Q:=Q) none none s).stk outputKey=Recount.sourceRow (TwoDirectFeedback.order (N n)) out ∧
      Ticks (TM1.step (tr machine)) t (packedTape raw.length (DirectBinaryJoin.input raw)) z := by sorry






end
end SharpSparseBases.Algorithm.Binary.DirectBinaryActual
