module
public import SharpSparseBases.AlgorithmMachineTwoWidthCircuitBound

/-! Actual Horner width circuit preserves its original four unary
dimension owners. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoWidthCircuit
open Turing
theorem eval_unchanged {S L:ℕ} (g:Fin L→UnaryHornerCircuit.Gate S) (i:ℕ) (v:Fin S→ℕ) (j:Fin S)
    (hj:∀ k:Fin L,j≠(g k).dst):
    UnaryHornerCircuit.evalFrom g i v j=v j:=by
  by_cases hi:i<L
  · rw [UnaryHornerCircuit.evalFrom,dite_eq_left hi]
    rw [eval_unchanged g (i+1) (UnaryHornerCircuit.update (g ⟨i,hi⟩) v) j hj]
    exact Function.update_of_ne (hj _) _ _
  · rw [UnaryHornerCircuit.evalFrom,dite_eq_right hi]
termination_by L-i
theorem result_small (N B R r:ℕ) (j:Fin S) (hj:j.val<8):
    result N B R r j=values N B R r j:=by
  apply eval_unchanged
  intro k h
  have he:=congrArg Fin.val h
  fin_cases k <;> norm_num [gates,gate,S] at he <;> omega
theorem input_preserved (N B R r:ℕ) (j:Fin S) (hj:j.val<8):
    (output N B R r).stk (.source j)=(input N B R r).stk (.source j):=by
  change List.replicate (result N B R r j) false=List.replicate (values N B R r j) false
  rw [result_small N B R r j hj]
end SharpSparseBases.Algorithm.Binary.TwoWidthCircuit
