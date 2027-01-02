module
public import Erdos1189.ActualPatternTrace
public import Erdos1189.DensityTableSizeReadback
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- As actual type multiplicities rise, the five control blocks have
nonincreasing total cardinality: only the switch-prime block changes. -/
theorem density_control_card_antitone (w v:ConstructionType large u x→ℕ)
    (hWV:∀ A,w A≤v A) (root:ℕ) (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ) (c:∀ a,Q a→Fin h→ℕ) :
    Fintype.card (ConstructionControl large root s t l D c (constructionWstar v))≤
      Fintype.card (ConstructionControl large root s t l D c (constructionWstar w)) := by
  have hS:switchPrimeCount large Q D (constructionWstar v)≤switchPrimeCount large Q D (constructionWstar w):=by
    unfold switchPrimeCount
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    apply Nat.mul_le_mul_left
    have hh:=constructionWstar_mono w v hWV j.val
    omega
  unfold ConstructionControl
  simp only [Fintype.card_sum]
  rw [switchPrime_card,switchPrime_card]
  omega

end Erdos1189
