module
public import SharpSparseBases.AlgorithmWeightedTerms
import all SharpSparseBases.WeightedGreedy
import Mathlib.Tactic

/-! # Polynomial-size list of literal weighted score terms -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.Algorithm
open WeightedGreedy WeightedMarked

def Kterms {R C N b : ℕ} (k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : List (CoefficientTerm (ColumnToken b N)) :=
  (List.ofFn fun c : Fin C =>
    (List.ofFn fun x : Fin R =>
      List.ofFn fun y : Fin R =>
        pairedScoreTerm (I x) (markColumns (I x) (marks x) c)
          (I y) (markColumns (I y) (marks y) c) k 1).flatten).flatten

theorem realizedScore_flatten {α : Type} (ts : List (List (CoefficientTerm α))) (word : List α) :
    realizedScore ts.flatten word = (ts.map fun l=>realizedScore l word).sum := by
  induction ts with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatten_cons,List.map_cons,List.sum_cons,realizedScore,List.map_append,List.sum_append]
    exact congrArg (_ + ·) ih

theorem realizedScore_ofFn {n : ℕ} {α : Type} (ts : Fin n → CoefficientTerm α)
    (word : List α) : realizedScore (List.ofFn ts) word =
      ∑ i,(ts i).multiplier*realizedCoefficient (ts i).factors (ts i).query word := by
  simp [realizedScore,List.map_ofFn,List.sum_ofFn]

theorem Kterms_realized {R C N b : ℕ} (k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (Y : WeightedMarked.Sample N b) :
    (realizedScore (Kterms k I marks) (tokenWord Y) : ℝ) = K k I marks Y := by
  classical
  unfold Kterms K Z Zmark
  rw [realizedScore_flatten,List.map_ofFn,List.sum_ofFn]
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  simp only [Function.comp_apply]
  rw [realizedScore_flatten,List.map_ofFn,List.sum_ofFn,pow_two,Finset.sum_mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  simp only [Function.comp_apply]
  rw [realizedScore_ofFn]
  push_cast
  apply Finset.sum_congr rfl
  intro y _
  rw [show (pairedScoreTerm (b:=b) (I x) (markColumns (I x) (marks x) c) (I y) (markColumns (I y) (marks y) c) k 1).multiplier = 1 from rfl]
  norm_num
  exact pairedScoreTerm_realized _ _ _ _ k 1 Y

theorem Kterms_length {R C N b : ℕ} (k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) :
    (Kterms (b:=b) k I marks).length = C*R*R := by
  simp [Kterms,List.length_flatten,List.map_ofFn,List.sum_ofFn,Finset.sum_const]
  ring

end SharpSparseBases.Algorithm
