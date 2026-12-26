module
public import SharpSparseBases.AlgorithmMachineTwoAllTrialsLoop

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
namespace TwoFrameCoordinate
deriving instance Fintype for Phase
end TwoFrameCoordinate
namespace TwoFrameCaps
deriving instance Fintype for Phase
end TwoFrameCaps
namespace TwoLibraryOps
deriving instance Fintype for Phase
end TwoLibraryOps
namespace TwoLibraryProgram
deriving instance Fintype for Phase
end TwoLibraryProgram
namespace TwoLibraryFanout
deriving instance Fintype for Phase
end TwoLibraryFanout
namespace TwoRawWidthAlias
deriving instance Fintype for Phase
end TwoRawWidthAlias
namespace TwoTrialRetire
deriving instance Fintype for Phase
end TwoTrialRetire
namespace TwoAllTrials
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoSampleRowSource
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
local instance childEq4 : DecidableEq Child:=inferInstance
local instance retireEq4 : DecidableEq TwoTrialRetire.Bank:=inferInstance
local instance selfEq4 : DecidableEq Bank:=inferInstance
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
def input (T:TwoTable R r N):Cfg:=
  cfg (some .next) (ready T [false]) ((TwoThresholdTriples.directAttempts r).reverse.flatMap TwoThresholdTriples.tripleRecord++[false]) [] []
def output (T:TwoTable R r N):Cfg:=
  cfg none (ready T (TrialList.queueWire ((directSampleTrials T).map payload))) [] [] []
def inputMax (X:ℕ):ℕ:=rawInputMax X 1+X^3*(6*X+4)+1
theorem record_len (z:Attempt):(TwoThresholdTriples.tripleRecord z).length=2*(z.1+z.2.1+z.2.2)+4:=by
  simp [TwoThresholdTriples.tripleRecord,TwoThresholdTriples.record,TwoThresholdTriples.tok,FieldParse.wire]
  omega
theorem input_bound (X:ℕ) (T:TwoTable R r N) (hN:N≤X) (hR:R≤X) (hr:r≤X):
    Bounded (input T).stk (inputMax X):=by
  have h:=TwoRawWidthAlias.input_bound X T 0 0 0 [false] hN hR hr (by simp) (by simp) (by simp)
  have hd:=data_bound X T hN hR hr
  have h':TwoRawWidthAlias.inputBound X T [false]≤rawInputMax X 1:=by unfold TwoRawWidthAlias.inputBound rawInputMax;simp;omega
  let zs:=(TwoThresholdTriples.directAttempts r).reverse
  have hs:(zs.flatMap TwoThresholdTriples.tripleRecord).length≤zs.length*(6*X+4):=by
    apply flat_len_bound
    intro z hz
    have hv:=attempts_valid r X hr z (by simpa [zs] using hz)
    rw [record_len];unfold validAttempt at hv;omega
  have hn:zs.length≤X^3:=by
    have h:=attempts_count r
    exact (by simpa [zs] using h : zs.length≤r^3).trans (by gcongr)
  have hwire:zs.length*(6*X+4)≤X^3*(6*X+4):=Nat.mul_le_mul_right _ hn
  intro j;cases j with
  | inr b=>
    cases b with
    | false=>
      change (zs.flatMap TwoThresholdTriples.tripleRecord++[false]).length≤_
      simp only [List.length_append,List.length_singleton,inputMax];omega
    | true=>simp [input,cfg,owners,inputMax]
  | inl j=>cases j with
    | inl j=>exact ((h j).trans h').trans (by unfold inputMax;omega)
    | inr j=>simp [input,cfg,owners,inputMax]

def tapeBound (X:ℕ):ℕ:=TwoAllCandidates.tapeClock (allClock X) (inputMax X)
theorem actual_one_tape (X:ℕ) (T:TwoTable R r N) (hR:0<R) (hr:0<r) (hN:0<N)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X):
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤tapeBound X,
      TrCfg (output T) z ∧ Ticks (TM1.step (tr machine)) n (packedTape (inputMax X) (input T)) z:=by
  obtain ⟨t,ht,h⟩:=actual_all_direct X T hR hr hN hNX hRX hrX
  have hb:=input_bound X T hNX hRX hrX
  obtain ⟨z,n,hn,htr,hRun⟩:=translate_run machine h (packedTape_related _ _ hb) _ 5 hb calls
  refine ⟨z,n,hn.trans ?_,htr,hRun⟩
  unfold tapeBound TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul ht (by omega)
end TwoAllTrials
end
end SharpSparseBases.Algorithm.Binary
