module
public import SharpSparseBases.AlgorithmMachineTwoAllDirectSource
public import SharpSparseBases.AlgorithmMachineTwoThresholdTriplesTape

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoAllDirectSource
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoSampleRowSource
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
local instance p1Finite : Fintype TwoTemplateBits.Phase := inferInstance
local instance p2Finite : Fintype TwoThresholdTriples.Phase := inferInstance
local instance p3Finite : Fintype TwoAllTrials.Phase := inferInstance
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
local instance eEq' : DecidableEq EBank:=inferInstance
local instance cEq' : DecidableEq TwoAllTrials.Child:=inferInstance
local instance rEq' : DecidableEq TwoTrialRetire.Bank:=inferInstance
local instance aEq' : DecidableEq AABank:=inferInstance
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
  have h:=TwoRawWidthAlias.input_bound X T 0 0 0 [false] hNX hRX hrX (by simp) (by simp) (by simp)
  have hd:=TwoAllTrials.data_bound X T hNX hRX hrX
  have h':TwoRawWidthAlias.inputBound X T [false]≤ inputMax X:=by unfold TwoRawWidthAlias.inputBound inputMax TwoAllTrials.rawInputMax;simp;omega
  intro j
  cases j with
  | inl j=>cases j with
    | value f=>cases f <;> simp [initial,cfg,owners,TwoThresholdTriples.owners,TwoThresholdTriples.tok,TwoThresholdTriples.val,inputMax,TwoAllTrials.rawInputMax]
    | _=>simp [initial,cfg,owners,TwoThresholdTriples.owners,TwoThresholdTriples.tok,inputMax,TwoAllTrials.rawInputMax]
  | inr j=>cases j with
    | inr j=>simp [initial,cfg,owners,inputMax]
    | inl j=>cases j with
      | inr b=>cases b <;> simp [initial,cfg,owners,TwoAllTrials.owners,inputMax,TwoAllTrials.rawInputMax]
      | inl j=>cases j with
        | inr j=>simp [initial,cfg,owners,TwoAllTrials.owners,inputMax]
        | inl j=>exact (h j).trans h'
theorem clock_le (X r:ℕ) (hr:r≤X):clock X r≤clock X X:=by
  unfold clock TwoThresholdTriples.lClock TwoThresholdTriples.kClock
  gcongr
def ordinaryBound (X:ℕ):ℕ:=TwoAllCandidates.tapeClock (clock X X) (inputMax X)
def output (T:TwoTable R r N):Cfg:=
  cfg none (TwoThresholdTriples.owners 0 0 0 (r+1) 2 1 0 0 [] []) (TwoAllTrials.output T).stk
theorem actual_one_tape (X:ℕ) (T:TwoTable R r N) (hR:0<R) (hr:0<r) (hN:0<N)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X):
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤ordinaryBound X,
      TrCfg (output T) z ∧ Ticks (TM1.step (tr machine)) n (packedTape (inputMax X) (initial T)) z:=by
  obtain ⟨t,ht,h⟩:=actual X T hR hr hN hNX hRX hrX
  have ht':t≤clock X X:=ht.trans (clock_le X r hrX)
  have hb:=input_bound X T hNX hRX hrX
  obtain ⟨z,n,hn,htr,hRun⟩:=translate_run machine h (packedTape_related _ _ hb) _ 5 hb calls
  refine ⟨z,n,hn.trans ?_,htr,hRun⟩
  unfold ordinaryBound TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul ht' (by omega)
end
end SharpSparseBases.Algorithm.Binary.TwoAllDirectSource
