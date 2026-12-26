module
public import SharpSparseBases.AlgorithmLocalFinite
public import SharpSparseBases.AlgorithmMachineLocalDense
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
universe u v
variable {I:Type u} {α:I→Type v} [Fintype I] [DecidableEq I]
  [∀ i,DecidableEq (α i)]

abbrev LocalRanks (F:∀i,Finset (α i)) (S:Finset I):=
  ∀ i:{i//i∈S},Fin (F i.val).card

noncomputable def localRankEquiv (F:∀i,Finset (α i)) (S:Finset I):
    LocalAssignment F S ≃ LocalRanks F S :=
  Equiv.piCongrRight fun i=>(Fintype.equivFin {a//a∈F i.val}).trans (finCongr (by simp))

omit [Fintype I] [∀ i,DecidableEq (α i)] in
theorem localRankMean (F:∀i,Finset (α i)) (S:Finset I)
    (base:SupportAssignment F) (f:SupportAssignment F→ℚ):
    localFiniteMean F S base f =
      (∑ ranks:LocalRanks F S,f (localExtend F S base ((localRankEquiv F S).symm ranks))) /
      (∏ i:{i//i∈S},(F i.val).card) := by
  classical
  unfold localFiniteMean
  rw [Fintype.card_congr (localRankEquiv F S),Fintype.card_pi]
  simp only [Fintype.card_fin]
  congr 1
  exact Fintype.sum_equiv (localRankEquiv F S) _ _ (fun _=>by simp)

end SharpSparseBases.Algorithm
