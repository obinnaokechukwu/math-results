module
public import SharpSparseBases.AlgorithmGridWidth
public import SharpSparseBases.AlgorithmSourceCounts
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

theorem RationalFits_invNat_bounded (n w:ℕ) (hw:n≤2^w) : RationalFits w (1/(n:ℚ)) := by
  by_cases hn:n=0
  · simpa [hn] using RationalFits_mono (Nat.zero_le w) RationalFits_zero
  · exact ⟨⟨1,n,by omega⟩,by simp [Fraction.value],⟨by simpa using Nat.one_le_pow w 2 (by decide),hw⟩⟩

theorem RationalFits_nat_bounded (n w:ℕ) (hw:n≤2^w) : RationalFits w (n:ℚ) := by
  exact ⟨⟨n,1,by decide⟩,by simp [Fraction.value],⟨by simpa using hw,Nat.one_le_pow w 2 (by decide)⟩⟩

variable {d R N C:ℕ} {Z:Fin d→Type}
 [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

omit [∀i,DecidableEq (Z i)] in
theorem gridBoxCost_width (costMid:Fin d→ℚ) (costLast:ℚ) (box:GridBox R N Z)
    (w s:ℕ) (hmid:∀i,RationalFits w (costMid i)) (hlast:RationalFits w costLast)
    (hR:R≤s) (hN:N≤s) (hZ:∀i,Fintype.card (Z i)≤s) :
    RationalFits (s+d*(w+s+1)+1+(w+s)+1) (gridBoxCost costMid costLast box) := by
  have hrow:RationalFits s (box.rows.card:ℚ):=RationalFits_nat_bounded _ _
    (((Finset.card_le_univ _).trans (by simpa using hR)).trans ((Nat.le_succ s).trans (pow_two_ge_succ s)))
  have hmid' (i:Fin d):RationalFits (w+s) (costMid i*(box.middle i).card):=
    RationalFits_mul (hmid i) (RationalFits_nat_bounded _ _
      (((Finset.card_le_univ _).trans (hZ i)).trans ((Nat.le_succ s).trans (pow_two_ge_succ s))))
  have hlast' : RationalFits (w+s) (costLast*box.last.card):=
    RationalFits_mul hlast (RationalFits_nat_bounded _ _
      (((Finset.card_le_univ _).trans (by simpa using hN)).trans ((Nat.le_succ s).trans (pow_two_ge_succ s))))
  have hsum := RationalFits_finset_sum (Finset.univ:Finset (Fin d)) (fun i=>costMid i*((box.middle i).card:ℚ))
    (w+s) (fun i _=>hmid' i)
  have hh:=RationalFits_add (RationalFits_add hrow hsum) hlast'
  simpa [gridBoxCost] using hh

omit [∀i,DecidableEq (Z i)] in
theorem actualTrial_ratio_width (costMid:Fin d→ℚ) (costLast:ℚ) (trial:Trial (Fin C) (GridBox R N Z))
    (remaining:Finset (Fin C)) (w s:ℕ)
    (hc:trial.cost=gridBoxCost costMid costLast trial.box)
    (hmid:∀i,RationalFits w (costMid i)) (hlast:RationalFits w costLast)
    (hR:R≤s) (hN:N≤s) (hC:C≤s) (hZ:∀i,Fintype.card (Z i)≤s) :
    RationalFits (s+d*(w+s+1)+1+(w+s)+1+s) (ratio remaining trial) := by
  unfold ratio
  rw [hc,div_eq_mul_inv]
  have hnum:=gridBoxCost_width costMid costLast trial.box w s hmid hlast hR hN hZ
  have hden:=RationalFits_invNat_bounded (newlyServed remaining trial).card s
    (((Finset.card_le_univ _).trans (by simpa using hC)).trans ((Nat.le_succ s).trans (pow_two_ge_succ s)))
  simpa [one_div] using RationalFits_mul hnum hden

end SharpSparseBases.Algorithm
