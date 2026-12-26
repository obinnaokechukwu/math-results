module
public import SharpSparseBases.AlgorithmMachineTwoDirectRankFront
public import SharpSparseBases.AlgorithmMachineTwoAllDirectTape

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
namespace TwoDirectRankFront
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoSampleRowSource
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
local instance rEq' : DecidableEq RB:=inferInstance
local instance cEq5 : DecidableEq TwoAllTrials.Child:=inferInstance
local instance rrEq5 : DecidableEq TwoTrialRetire.Bank:=inferInstance
local instance aEq5 : DecidableEq TwoAllTrials.Bank:=inferInstance
local instance tEq' : DecidableEq TB:=inferInstance
local instance bEq' : DecidableEq Bank:=inferInstance
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
variable {N R r:ℕ}
def inputMax (X:ℕ):ℕ:=TwoAllTrials.rawInputMax X 1+3
theorem input_bound (X:ℕ) (T:TwoTable R r N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X):
    Bounded (initial T).stk (inputMax X):=by
  have h:=TwoAllDirectSource.input_bound X T hNX hRX hrX
  intro j;cases j with
  | inl j=>simp [initial,cfg,owners]
  | inr j=>cases j with
    | inr j=>simp [initial,cfg,owners]
    | inl j=>
      change (Function.update (TwoAllDirectSource.initial T).stk (libBank .table) [] j).length≤_
      by_cases e:j=libBank .table
      · subst j;simp
      · rw [Function.update_of_ne e];exact h j

def clockMax (X:ℕ):ℕ:=2*X+3+TwoDenseRankPreserve.clockBound X X X+TwoAllDirectSource.clock X X+1
theorem clock_le (N R r X:ℕ) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X):
    clock X N R r≤clockMax X:=by
  unfold clock clockMax TwoDenseRankPreserve.clockBound TwoDenseRankPreserve.rowBound TwoDenseRankPreserve.rankTableBound
    TwoAllDirectSource.clock TwoThresholdTriples.lClock TwoThresholdTriples.kClock
  gcongr

def ordinaryBound (X:ℕ):ℕ:=TwoAllCandidates.tapeClock (clockMax X) (inputMax X)
theorem actual_one_tape (X:ℕ) (T:TwoTable R r N) (hR:0<R) (hr:0<r) (hN:0<N)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X):
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤ordinaryBound X,
      TrCfg (cfg none (TwoDenseRankPreserve.finalWords T)
        (TwoAllDirectSource.cfg none (TwoThresholdTriples.owners 0 0 0 (r+1) 2 1 0 0 [] [])
          (TwoAllTrials.output T).stk).stk) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputMax X) (initial T)) z:=by
  obtain ⟨t,ht,h⟩:=actual X T hR hr hN hNX hRX hrX
  have ht':t≤clockMax X:=ht.trans (clock_le N R r X hNX hRX hrX)
  have hb:=input_bound X T hNX hRX hrX
  obtain ⟨z,n,hn,htr,hRun⟩:=translate_run machine h (packedTape_related _ _ hb) _ 5 hb calls
  refine ⟨z,n,hn.trans ?_,htr,hRun⟩
  unfold ordinaryBound TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul ht' (by omega)
end TwoDirectRankFront
end
end SharpSparseBases.Algorithm.Binary
