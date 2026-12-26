module
public import SharpSparseBases.AlgorithmMachineTwoInitialClock
public import SharpSparseBases.AlgorithmMachineTwoAllTape
public import SharpSparseBases.AlgorithmMachineRawArgmaxTape

/-! Actual original table initial score words on an ordinary one-tape
machine. The finite control and actual starting storage are bounded;
the source trace is the exact J and 2K computation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
set_option synthInstance.maxSize 10000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
noncomputable section
namespace TwoInitialScale
deriving instance Fintype for Phase
end TwoInitialScale
namespace TwoTableInitial
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoScoreSource TwoFrameBounds TwoCountJobs TwoTableLoopSource
variable {N R r:ℕ} {Z:Fin 0→Type}
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def frameLen (X N R r B:ℕ):ℕ:=
  let V:=scaleWidth N B R r
  frameSize X N R r 0 B V B+RawScoreLoop.inputLength V [1] []

theorem initial_bound (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hB:B≤X) (hk:k≤B+1):
    Bounded (input T k B hR hr).stk (frameLen X N R r B):=by
  let v:=scaleWidth N B R r
  let W:=frameSize X N R r 0 B v B
  have hV:width N B≤v:=scaleWidth_le N B R r
  have h1:1<2^v:=by have hp:=pow_two_ge_succ v;unfold v scaleWidth at *;omega
  have hJ:=branch_bound false X B v B k 1 T emptyPrefix hR hr hN hNX hB le_rfl hk hV h1
  have hK:=branch_bound true X B v B k 1 T emptyPrefix hR hr hN hNX hB le_rfl hk hV h1
  have hW:W≤frameLen X N R r B:=by change W≤W+RawScoreLoop.inputLength v [1] [];omega
  intro j
  cases j with
  | inl j=>
    rcases j with ⟨b,j⟩;cases b
    · change (TwoTableBoth.park false (TwoTableBoth.branchIn false B v B k 1 T emptyPrefix hR hr [false]) j).length≤_
      unfold TwoTableBoth.park
      split
      · simp
      · exact (hJ j).trans hW
    · exact (hK j).trans hW
  | inr j=>
    change (ready v j).length≤_
    unfold ready
    split
    · simp
    · have h:=RawScoreLoop.input_bound v 0 0 [1] []
      cases j with
      | inl j=>
        rcases j with ⟨b,j⟩
        have hj:((RawScoreLoop.input v 0 0 [1] []).stk j).length≤RawScoreLoop.inputLength v [1] []:=h j
        cases b <;> exact hj.trans (by change RawScoreLoop.inputLength v [1] []≤W+RawScoreLoop.inputLength v [1] [];omega)
      | inr j=>cases j <;> simp [TwoInitialScale.input,TwoInitialScale.owners]

theorem actual_initial_one_tape (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hB:B≤X) (hk:k≤B+1):
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤TwoAllCandidates.tapeClock (TwoInitialClock.initialClock X B T) (frameLen X N R r B),
      TrCfg (output T k B hR hr) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (frameLen X N R r B) (input T k B hR hr)) z:=by
  obtain ⟨n,hn,h⟩:=TwoInitialClock.actual_initial_bounded X T k B hR hr hN hNX hB hk
  have hB:=initial_bound X T k B hR hr hN hNX hB hk
  obtain ⟨z,m,hm,hz,hRun⟩:=translate_run machine h (packedTape_related _ _ hB) _ 5 hB stack_calls
  refine ⟨z,m,hm.trans ?_,hz,hRun⟩
  unfold TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul hn (by omega)
end TwoTableInitial
end
end SharpSparseBases.Algorithm.Binary
