module
public import SharpSparseBases.AlgorithmMachineTwoAllTrialsCore
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoAllTrials
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
variable {N R r:ℕ}
theorem input_param (T:TwoTable R r N) (k B t:ℕ) (q:List Bool):
    let s:Child→List Bool:=(TwoRawWidthAlias.rawInput T k B t q).stk
    s=Function.update (Function.update (Function.update (ready T q) (param 0) (List.replicate B false))
        (param 1) (List.replicate k false)) (param 2) (List.replicate t false):=by
  intro s
  funext j
  cases j with
  | inl j=>cases j with
    | source i=>fin_cases i <;> simp [s,ready,TwoRawWidthAlias.rawInput,TwoRawWidthAlias.input,TwoRawWidthAlias.owners,
        TwoRawWidthAlias.parkedWidth,TwoRawWidthAlias.shared,TwoWidthCircuit.input,UnaryHornerCircuit.cfg,FiniteFanout.owners,
        TwoWidthCircuit.values,UnaryHornerGate.words,UnaryHornerGate.tok,LocalUnaryAddress.tokens,param]
    | child j=>rfl
    | work=>rfl
  | inr j=>cases j with
    | inr j=>cases j <;> rfl
    | inl j=>
      cases j with
      | data j=>
        cases j with
        | inl j=>
          cases j <;> try (rename_i b;cases b)
          all_goals simp [s,ready,TwoRawWidthAlias.rawInput,TwoRawWidthAlias.input,TwoRawWidthAlias.owners,TwoRawWidthAlias.rawLib,
            TwoLibraryFanout.owners,TwoLibrarySource.input,TwoLibraryOps.base,TwoLibraryOps.aux,param]
        | inr j=>cases j <;> rfl
      | work j=>rfl
end SharpSparseBases.Algorithm.Binary.TwoAllTrials
