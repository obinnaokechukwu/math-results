module
public import SharpSparseBases.AlgorithmMachineDirectBinaryJoin
public import SharpSparseBases.AlgorithmMachineTwoDirectRawCore
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectBinaryActual
open Turing Turing.TM2to1 CountedStackCompiler
open TwoSampleRowSource TwoDirectFeedback
open TwoDirectRawProgram
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
abbrev B:=TwoDirectRawProgram.Bank
abbrev Q:=TwoDirectRawProgram.Phase
def sourceKey : Fin 4→B := ![
  .raw (.ready (.setup (.data (.front TwoOriginalFront.table)))),
  .raw (.ready TwoOriginalReady.NKey),
  .raw (.ready TwoOriginalReady.CKey),
  .raw (.ready TwoOriginalReady.xKey)]
set_option linter.unusedTactic false in
theorem sourceKey_inj : Function.Injective sourceKey := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h
def layout:Fin 4↪B:=⟨sourceKey,sourceKey_inj⟩
def entry:Q:=.raw (.ready (.setup (.data (.front (.dense (.packet .next))))))
theorem input_at (tab:List Bool) (N C x:ℕ) (i:Fin 4):
    (TwoDirectRawProgram.input tab N C x).stk (sourceKey i)=DirectBinaryJoin.values tab N C x i:=by
  fin_cases i <;> rfl
set_option linter.unusedTactic false in
theorem input_else (tab:List Bool) (N C x:ℕ) (j:B) (h:∀ i,j≠sourceKey i):
    (TwoDirectRawProgram.input tab N C x).stk j=[]:=by
  cases j with
  | raw j =>
    cases j with
    | ready j =>
      cases j with
      | setup j =>
        cases j with
        | data j =>
          cases j with
          | front j =>
            cases j with
            | dense j =>
              cases j with
              | packet j => cases j <;> first | rfl | exact False.elim (h 0 rfl)
              | row j => cases j <;> first | rfl | exact False.elim (h 1 rfl)
              | dense => rfl
            | r => exact False.elim (h 2 rfl)
            | req j => simp [TwoDirectRawProgram.input,TwoDirectRawLayout.rawOwners,TwoOriginalPivotWidth.input,TwoOriginalPivotWidth.owners,TwoOriginalReady.input,TwoOriginalReady.owners,TwoOriginalSetup.input,TwoOriginalSetup.owners,TwoOriginalData.input,TwoOriginalData.owners,TwoOriginalFront.input,TwoOriginalFront.cfg,TwoOriginalFront.owners]
            | work => rfl
          | res j => simp [TwoDirectRawProgram.input,TwoDirectRawLayout.rawOwners,TwoOriginalPivotWidth.input,TwoOriginalPivotWidth.owners,TwoOriginalReady.input,TwoOriginalReady.owners,TwoOriginalSetup.input,TwoOriginalSetup.owners,TwoOriginalData.input,TwoOriginalData.owners]
          | work => rfl
        | seed j => cases j <;> first | rfl | exact False.elim (h 3 rfl)
      | feedback j => simp [TwoDirectRawProgram.input,TwoDirectRawLayout.rawOwners,TwoOriginalPivotWidth.input,TwoOriginalPivotWidth.owners,TwoOriginalReady.input,TwoOriginalReady.owners]
    | width j => simp [TwoDirectRawProgram.input,TwoDirectRawLayout.rawOwners,TwoOriginalPivotWidth.input,TwoOriginalPivotWidth.owners]
  | _ => rfl
theorem seed_eq (tab:List Bool) (N C x:ℕ):
    DirectBinaryJoin.seed layout tab N C x=(TwoDirectRawProgram.input tab N C x).stk:=by
  funext j
  by_cases h:∃i,j=sourceKey i
  · obtain ⟨i,rfl⟩:=h
    exact (DirectBinaryJoin.seed_at layout tab N C x i).trans (input_at tab N C x i).symm
  · rw [DirectBinaryJoin.seed_else layout tab N C x j (fun i hi=>h ⟨i,hi⟩)]
    exact (input_else tab N C x j (fun i hi=>h ⟨i,hi⟩)).symm
def machine:=DirectBinaryJoin.machine layout entry TwoDirectRawProgram.machine
def outputKey:DirectBinaryJoin.Bank B:=.core TwoDirectRawProgram.bestKey
end
end SharpSparseBases.Algorithm.Binary.DirectBinaryActual
