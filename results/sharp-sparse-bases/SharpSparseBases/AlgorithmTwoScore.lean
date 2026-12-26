module
public import SharpSparseBases.AlgorithmTwoSourceExpectation
import all SharpSparseBases.UnweightedWitness
import Mathlib.Tactic

/-! # Source first and second score on an arbitrary fixed prefix.
The rational DP is summed over literal current targets and rows. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {Z : Fin 0→Type} {N p l k : ℕ}

noncomputable def twoJDP (l k : ℕ) (T : SolvedTable X A Z (Fin N)) (pre : Fin p→Fin N) : ℚ :=
  ∑ a : A,∑ x : X,firstMultiplicityDP l k N (occurrenceCount pre) (solvedColumnKind T x a)

noncomputable def twoKDP (l k : ℕ) (T : SolvedTable X A Z (Fin N)) (pre : Fin p→Fin N) : ℚ :=
  ∑ a : A,∑ x : X,∑ y : X,pairMultiplicityDP l k N (occurrenceCount pre)
    (solvedColumnKind T x a) (solvedColumnKind T y a)

theorem twoJDP_source (hk : 0<k) (hN : 0<N) (T : SolvedTable X A Z (Fin N))
    (pre : Fin p→Fin N) :
    (twoJDP l k T pre:ℝ)=
      (∑ tail : Fin l→Fin N,∑ a : A,totalMarkedCount (k:=k) T a (completeTwoSample pre tail))/(N:ℝ)^l := by
  unfold twoJDP
  push_cast
  simp_rw [firstMultiplicityDP_source hk hN,←Finset.sum_div, totalMarkedCount]
  congr 1
  calc
    _ = ∑ a : A,∑ tail : Fin l→Fin N,∑ x : X,rowMarkedCount (k:=k) T x a (completeTwoSample pre tail) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem twoKDP_source (hk : 0<k) (hN : 0<N) (T : SolvedTable X A Z (Fin N))
    (pre : Fin p→Fin N) :
    (twoKDP l k T pre:ℝ)=
      (∑ tail : Fin l→Fin N,∑ a : A,(totalMarkedCount (k:=k) T a (completeTwoSample pre tail))^2)/(N:ℝ)^l := by
  unfold twoKDP
  push_cast
  simp_rw [pairMultiplicityDP_source hk hN,←Finset.sum_div,totalMarkedCount,pow_two,Finset.sum_mul,Finset.mul_sum]
  congr 1
  let f (a : A) (x y : X) (tail : Fin l→Fin N) :=
    rowMarkedCount (k:=k) T x a (completeTwoSample pre tail) * rowMarkedCount (k:=k) T y a (completeTwoSample pre tail)
  change (∑ a,∑ x,∑ y,∑ tail,f a x y tail)=∑ tail,∑ a,∑ x,∑ y,f a x y tail
  calc
    _ = ∑ a,∑ x,∑ tail,∑ y,f a x y tail := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ a,∑ tail,∑ x,∑ y,f a x y tail := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

noncomputable def twoScoreDP (l k : ℕ) (T : SolvedTable X A Z (Fin N)) (pre : Fin p→Fin N)
    (weight : ℚ) : ℚ := weight*twoJDP l k T pre-twoKDP l k T pre

theorem twoScoreDP_source (hk : 0<k) (hN : 0<N) (T : SolvedTable X A Z (Fin N))
    (pre : Fin p→Fin N) (weight : ℚ) :
    (twoScoreDP l k T pre weight:ℝ)=
      (∑ tail : Fin l→Fin N,((weight:ℝ)*(∑ a : A,totalMarkedCount (k:=k) T a (completeTwoSample pre tail))-
        ∑ a : A,(totalMarkedCount (k:=k) T a (completeTwoSample pre tail))^2))/(N:ℝ)^l := by
  unfold twoScoreDP
  push_cast
  rw [twoJDP_source hk hN,twoKDP_source hk hN,Finset.sum_sub_distrib,←Finset.mul_sum,sub_div]
  ring

end SharpSparseBases.Algorithm
