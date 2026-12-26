module
public import SharpSparseBases.AlgorithmMachineWeightedGroupLiteral
public import SharpSparseBases.AlgorithmTrialDomains
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroup
open scoped BigOperators
open SharpSparseBases.Algorithm
variable {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]

theorem skip_group (order:∀i,List (Z i)) (ho:∀i x,x∈order i) (seedValue:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
    (globalN A v:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ)
    (h:dyadicClass (restrictRemaining E remaining) v=∅ ∨ quota b remaining.card A v=0):
    sampledLengthsTrial order ho seedValue E globalN A v remaining b hN costMid costLast=[]:=by
  unfold sampledLengthsTrial
  dsimp only
  change (if dyadicClass (restrictRemaining E remaining) v=∅ ∨ quota b remaining.card A v=0 then [] else _)=_
  rw [ite_eq_left h]

omit [∀i,Fintype (Z i)] in
theorem positive_mult_from_class (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (v:ℕ) (h:dyadicClass (restrictRemaining E remaining) v≠∅):
    0<2^v ∧ 2^v≤remaining.card:=⟨by positivity,class_exponent_le_current E remaining (Finset.ne_empty_iff_nonempty.mp h)⟩

end SharpSparseBases.Algorithm.Binary.WeightedGroup
