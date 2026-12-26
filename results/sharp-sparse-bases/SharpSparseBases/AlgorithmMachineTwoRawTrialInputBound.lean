module
public import SharpSparseBases.AlgorithmMachineTwoRawTrialBounded

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoRawWidthAlias
open Turing CountedStackCompiler
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
variable {N R r:ℕ}
def inputBound (X:ℕ) (T:TwoTable R r N) (out:List Bool):ℕ:=
  X+3+(TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length+
    (DenseRowRead.dense (available T)).length+(DenseRowRead.markedDense (available T) (marks T)).length+out.length
theorem input_bound (X:ℕ) (T:TwoTable R r N) (k B t:ℕ) (out:List Bool)
    (hN:N≤X) (hR:R≤X) (hr:r≤X) (hk:k≤X) (hB:B≤X) (ht:t≤X):
    Bounded (rawInput T k B t out).stk (inputBound X T out):=by
  intro j
  cases j with
  | inl j=>cases j with
    | source i=>fin_cases i <;> simp [rawInput,input,owners,parkedWidth,shared,TwoWidthCircuit.input,UnaryHornerCircuit.cfg,TwoWidthCircuit.values,
        FiniteFanout.owners,UnaryHornerGate.words,UnaryHornerGate.tok,LocalUnaryAddress.tokens,inputBound] <;> omega
    | child j=>simp [rawInput,input,owners,parkedWidth,TwoWidthCircuit.input,UnaryHornerCircuit.cfg,FiniteFanout.owners,inputBound]
    | work=>simp [rawInput,input,owners,parkedWidth,TwoWidthCircuit.input,UnaryHornerCircuit.cfg,FiniteFanout.owners,inputBound]
  | inr j=>cases j with
    | inl j=>
      cases j with
      | data j=>
        cases j with
        | inl j=>
          cases j <;> try (rename_i b;cases b)
          all_goals simp [rawInput,input,owners,TwoLibraryFanout.owners,rawLib,TwoLibrarySource.input,TwoLibraryOps.base,inputBound] <;> omega
        | inr j=>cases j <;> simp [rawInput,input,owners,TwoLibraryFanout.owners,rawLib,TwoLibrarySource.input,TwoLibraryOps.base,inputBound] <;> omega
      | work j=>simp [rawInput,input,owners,TwoLibraryFanout.owners,rawLib,TwoLibrarySource.input,TwoLibraryOps.base,inputBound]
    | inr j=>cases j <;> simp [rawInput,input,owners,TwoLibraryFanout.owners,inputBound]
end SharpSparseBases.Algorithm.Binary.TwoRawWidthAlias
