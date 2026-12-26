module
public import SharpSparseBases.AlgorithmMachineTwoTrialRetire

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTrialRetire
open TwoSampleRowSource TwoRawWidthAlias
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
variable {N R r:ℕ}
theorem reset_exact (T:TwoTable R r N) (k B t:ℕ) (out newOut:List Bool)
    (g:Child→List Bool)
    (hout:g resultOwner=newOut)
    (hlib:∀ j:TwoFrameLibrary.Base,g (.inr (.inl (TwoLibraryOps.base j)))=
        TwoFrameLibrary.value N R r B k t (TwoTableRead.tableWire (TwoTableRead.sourceRows T))
          (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) out j)
    (hw:∀ j:WBank,g (.inl j)=
        (prepared N R r B k t (TwoTableRead.tableWire (TwoTableRead.sourceRows T))
          (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) out).stk (.inl j)):
    output g=(rawInput T 0 0 0 newOut).stk:=by
  simp only [resultOwner,TwoLibraryFanout.recordOwner,TwoSampleTrialMachine.emitSlot] at hout
  simp only [TwoLibraryOps.base] at hlib
  funext j
  cases j with
  | inl j=>cases j with
    | source i=>
      fin_cases i <;>
        simp [output,drained,keep,permanent,resultOwner,TwoLibraryFanout.recordOwner,TwoSampleTrialMachine.emitSlot,oldTail,hw,rawInput,input,prepared,TwoRawWidthAlias.owners,parkedWidth,shared,
          TwoWidthCircuit.input_preserved N B R r 1 (by decide),
          TwoWidthCircuit.input_preserved N B R r 2 (by decide),
          TwoWidthCircuit.input_preserved N B R r 3 (by decide),TwoWidthCircuit.input,UnaryHornerCircuit.cfg,FiniteFanout.owners,UnaryHornerGate.words,UnaryHornerGate.tok,LocalUnaryAddress.tokens,TwoWidthCircuit.values] <;> first | rfl | (change (TwoWidthCircuit.output N B R r).stk (.source 2)=_;rw [TwoWidthCircuit.input_preserved N B R r 2 (by decide)];rfl) | (change (TwoWidthCircuit.output N B R r).stk (.source 3)=_;rw [TwoWidthCircuit.input_preserved N B R r 3 (by decide)];rfl)
    | child j=>rfl
    | work=>rfl
  | inr j=>cases j with
    | inl j=>cases j with
      | data j=>cases j with
        | inl b=>
          cases b <;> try (rename_i b;cases b)
          all_goals simp [output,drained,keep,permanent,resultOwner,TwoLibraryFanout.recordOwner,TwoSampleTrialMachine.emitSlot,oldTail,rawInput,input,TwoRawWidthAlias.owners,
            TwoLibraryFanout.owners,rawLib,TwoLibrarySource.input,TwoLibraryOps.base,hout,hlib,TwoFrameLibrary.value,TwoLibraryOps.base]
        | inr j=>cases j <;> rfl
      | work i=>rfl
    | inr j=>cases j with
      | inl j=>
        by_cases e:Sum.inr (Sum.inr (Sum.inl j))=resultOwner
        · rw [e];rfl
        · simp [output,drained,keep,permanent,e,oldTail,rawInput,input,TwoRawWidthAlias.owners,TwoLibraryFanout.owners]
      | inr j=>cases j;rfl
end SharpSparseBases.Algorithm.Binary.TwoTrialRetire
