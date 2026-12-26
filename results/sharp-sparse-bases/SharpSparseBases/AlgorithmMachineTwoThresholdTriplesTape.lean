module
public import SharpSparseBases.AlgorithmMachineTwoThresholdTriplesSource
public import SharpSparseBases.AlgorithmMachineTwoAllTape

/-! Actual direct H2 parameter enumeration, including its genuine
finite ordinary single-tape compiler and explicit fixed polynomial
clock. Reverse record order is intentional for subsequent prepend of
actual computed trial records, which restores the source order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoThresholdTriples
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
noncomputable section
deriving instance Fintype for Phase
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
def input (r:ℕ):Cfg:=cfg (some .lNext) none r 0 0 1 2 1 0 0 [] [false]
theorem input_bound (r:ℕ):Bounded (input r).stk (r+2):=by
  intro j;cases j with
  | value f=>cases f <;> simp [input,cfg,owners,tok,val]
  | _=>simp [input,cfg,owners,tok]
def ordinaryClock (r:ℕ):ℕ:=TwoAllCandidates.tapeClock (r*lClock (r+1) 0+2) (r+2)
theorem actual_attempts_one_tape (r:ℕ):
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤ordinaryClock r,
      TrCfg (cfg none none 0 0 0 (r+1) 2 1 0 0 [] ((directAttempts r).reverse.flatMap tripleRecord++[false])) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (r+2) (input r)) z:=by
  obtain ⟨t,ht,h⟩:=encoded_source_attempts r
  have hB:=input_bound r
  obtain ⟨z,n,hn,htr,hRun⟩:=translate_run machine h (packedTape_related _ _ hB) _ 4 hB stack_calls
  refine ⟨z,n,hn.trans ?_,htr,hRun⟩
  unfold ordinaryClock TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul ht (by omega)
end
end SharpSparseBases.Algorithm.Binary.TwoThresholdTriples
