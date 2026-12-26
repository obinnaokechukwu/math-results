module
public import SharpSparseBases.AlgorithmWeightedScore
import all SharpSparseBases.WeightedGreedy
import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.Algorithm
open WeightedGreedy WeightedMarked

def pairTerm {N C b : ℕ} (k : ℕ) (I : Finset (Fin N)) (marks : Fin N→Finset (Fin C))
    (p : Fin b × Fin b) (q : Fin N × Fin N) : CoefficientTerm (ColumnToken b N) :=
  pairScoreTerm I k (if p.1<p.2 ∧ ¬Disjoint (marks q.1) (marks q.2) then 1 else 0)
    p.1 p.2 q.1 q.2

def penaltyTerms {N C b : ℕ} (k : ℕ) (I : Finset (Fin N))
    (marks : Fin N→Finset (Fin C)) : List (CoefficientTerm (ColumnToken b N)) :=
  (List.ofFn fun i : Fin b =>
    (List.ofFn fun j : Fin b =>
      (List.ofFn fun a : Fin N =>
        List.ofFn fun d : Fin N => pairTerm k I marks (i,j) (a,d)).flatten).flatten).flatten

private theorem pairTerm_value {N C b : ℕ} (k : ℕ) (I : Finset (Fin N))
    (marks : Fin N→Finset (Fin C)) (i j : Fin b) (a d : Fin N) (Y : WeightedMarked.Sample N b) :
    (realizedScore [pairTerm k I marks (i,j) (a,d)] (tokenWord Y) : ℝ) =
      ∑ D∈witnessSets b k, indicator
        (i<j ∧ ¬Disjoint (marks a) (marks d) ∧ i∈D ∧ j∈D ∧ success I Y D ∧ Y i=a ∧ Y j=d) := by
  classical
  simp only [realizedScore,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Rat.cast_mul]
  unfold pairTerm
  let c : ℚ := if i<j ∧ ¬Disjoint (marks a) (marks d) then 1 else 0
  change (c : ℝ) * ↑(realizedCoefficient (pairScoreTerm I k c i j a d).factors [k,0] (tokenWord Y)) = _
  rw [pairScoreTerm_realized,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  by_cases h : i<j ∧ ¬Disjoint (marks a) (marks d)
  · simp [c,h.1,h.2,indicator]
  · have hn : ¬(i<j ∧ ¬Disjoint (marks a) (marks d) ∧ i∈D ∧ j∈D ∧ success I Y D ∧ Y i=a ∧ Y j=d) := by tauto
    simp [c,h,indicator,hn]

private theorem penalty_expansion {N C b : ℕ} (k : ℕ) (I : Finset (Fin N))
    (marks : Fin N→Finset (Fin C)) (Y : WeightedMarked.Sample N b) :
    (realizedScore (penaltyTerms k I marks) (tokenWord Y) : ℝ) =
    ∑ i : Fin b,∑ j : Fin b,∑ a : Fin N,∑ d : Fin N,∑ D∈witnessSets b k,
      indicator (i<j ∧ ¬Disjoint (marks a) (marks d) ∧ i∈D ∧ j∈D ∧ success I Y D ∧ Y i=a ∧ Y j=d) := by
  classical
  unfold penaltyTerms
  simp only [realizedScore_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  rw [realizedScore_ofFn]
  push_cast
  apply Finset.sum_congr rfl
  intro d _
  convert pairTerm_value k I marks i j a d Y using 1
  simp [realizedScore]

private theorem fixedPair_value {N C b : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset (Fin C))
    (Y : WeightedMarked.Sample N b) (D : Finset (Fin b)) (i j : Fin b) :
    (∑ a : Fin N,∑ d : Fin N, indicator
      (i<j ∧ ¬Disjoint (marks a) (marks d) ∧ i∈D ∧ j∈D ∧ success I Y D ∧ Y i=a ∧ Y j=d)) =
      indicator (i<j ∧ ¬Disjoint (marks (Y i)) (marks (Y j)) ∧ i∈D ∧ j∈D ∧ success I Y D) := by
  classical
  rw [Finset.sum_eq_single (Y i)]
  · rw [Finset.sum_eq_single (Y j)]
    · simp [indicator]
    · intro d _ hd
      have hh : Y j≠d := Ne.symm hd
      simp [indicator,hh]
    · simp
  · intro a _ ha
    have hh : Y i≠a := Ne.symm ha
    simp [indicator,hh]
  · simp

theorem penaltyTerms_realized {N C b : ℕ} (k : ℕ) (I : Finset (Fin N))
    (marks : Fin N→Finset (Fin C)) (Y : WeightedMarked.Sample N b) :
    (realizedScore (penaltyTerms k I marks) (tokenWord Y) : ℝ) =
      ∑ D∈witnessSets b k,indicator (success I Y D) * (badPairs marks Y D).card := by
  classical
  rw [penalty_expansion]
  -- Swap only finite sums; no exponential enumeration in the evaluator.
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=witnessSets b k)]
  apply Finset.sum_congr rfl
  intro D _
  simp_rw [fixedPair_value]
  by_cases h : success I Y D
  · simp only [h,and_true,indicator,ite_true,one_mul]
    rw [←Finset.sum_product']
    have he : ∀ p : Fin b × Fin b,
        (p.1<p.2 ∧ ¬Disjoint (marks (Y p.1)) (marks (Y p.2)) ∧ p.1∈D ∧ p.2∈D) ↔
        p ∈ badPairs marks Y D := by
      intro p
      simp [badPairs,slotPairs]
      tauto
    simp_rw [he]
    rw [←Finset.sum_filter]
    simp
  · simp [h,indicator]

end SharpSparseBases.Algorithm
