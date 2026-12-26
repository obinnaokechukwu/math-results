module
public import SharpSparseBases.AlgorithmTwoConditional
public import SharpSparseBases.AlgorithmTwoRowCoefficient
import Mathlib.Tactic

/-! # Exact first and paired source moments conditional on a fixed prefix. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {X A : Type} [Fintype A] [DecidableEq A] {Z : Fin 0→Type} {N p l k : ℕ}

def completeTwoSample (pre : Fin p→Fin N) (tail : Fin l→Fin N) :
    UnweightedSample Z (Fin N) (p+l) :=
  (fun i=>Fin.elim0 i,Fin.addCases pre tail)

theorem occurrenceCount_complete (pre : Fin p→Fin N) (tail : Fin l→Fin N) (j : Fin N) :
    occurrenceCount (completeTwoSample (Z:=Z) pre tail).2 j =
      occurrenceCount pre j+occurrenceCount tail j := by
  classical
  change occurrenceCount (Fin.addCases pre tail) j = occurrenceCount pre j + occurrenceCount tail j
  unfold occurrenceCount
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Fin.sum_univ_add]
  simp

/-- Literal rational coefficient DP equals the uniform first-moment average
of actual completed samples extending the prefix. -/
theorem firstMultiplicityDP_source (hk : 0<k) (hN : 0<N)
    (T : SolvedTable X A Z (Fin N)) (x : X) (a : A) (pre : Fin p→Fin N) :
    (firstMultiplicityDP l k N (occurrenceCount pre) (solvedColumnKind T x a):ℝ) =
      (∑ tail : Fin l→Fin N,rowMarkedCount (k:=k) T x a (completeTwoSample pre tail))/(N:ℝ)^l := by
  rw [firstMultiplicityDP_expectation hN]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro tail _
  rw [rowMarkedCount_completedCoeff hk]
  simp_rw [occurrenceCount_complete]

/-- Both marked tests use the *same* completed sample, exactly as in
the source paired expectation. -/
theorem pairMultiplicityDP_source (hk : 0<k) (hN : 0<N)
    (T : SolvedTable X A Z (Fin N)) (x y : X) (a : A) (pre : Fin p→Fin N) :
    (pairMultiplicityDP l k N (occurrenceCount pre) (solvedColumnKind T x a) (solvedColumnKind T y a):ℝ) =
      (∑ tail : Fin l→Fin N,rowMarkedCount (k:=k) T x a (completeTwoSample pre tail)*
        rowMarkedCount (k:=k) T y a (completeTwoSample pre tail))/(N:ℝ)^l := by
  rw [pairMultiplicityDP_expectation hN]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro tail _
  rw [rowMarkedCount_completedCoeff hk,rowMarkedCount_completedCoeff hk]
  simp_rw [occurrenceCount_complete]

end SharpSparseBases.Algorithm
