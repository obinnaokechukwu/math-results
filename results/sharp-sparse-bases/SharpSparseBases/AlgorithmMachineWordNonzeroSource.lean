module
public import SharpSparseBases.AlgorithmMachineWordNonzero
public import SharpSparseBases.AlgorithmMachineBinaryWord
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WordNonzero
open Turing
open ConditionalTM2 (Ticks)
theorem any_value (word:List Bool):word.any id=decide (0<value word):=by
  induction word with
  | nil=>rfl
  | cons x xs ih=>
    cases x
    · simp [List.any_cons,value,ih]
    · simp [List.any_cons,value]
theorem reverse_any (word:List Bool):word.reverse.any id=word.any id:=by
  induction word with
  | nil=>rfl
  | cons x xs ih=>simp [List.reverse_cons,List.any_append,ih,Bool.or_comm]
theorem encoded_bits (w n:ℕ) (h:n<2^w):
    Ticks (TM2.step machine) (2*w+3) (cfg (some (.scan false)) none (bits w n).reverse [])
      (cfg none (some (decide (0<n))) (bits w n).reverse []) :=by
  have h:=encoded (bits w n).reverse none
  rwa [List.length_reverse,bits_length,reverse_any,any_value,value_bits (w:=w) (n:=n) (by assumption)] at h
end SharpSparseBases.Algorithm.Binary.WordNonzero
