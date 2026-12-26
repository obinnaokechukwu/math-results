module

public import WindowAgreement

import NatWeightedAgreement
import DyadicSignWeights

@[expose] public section

/-! Actual finite single-guess count at a sufficient dyadic bias. -/

namespace TwoTapes.WindowList

open TwoTapes.DyadicSignBlockBounds

noncomputable def reciprocalAgreementCount (G E errorCap : Nat) : Nat :=
  let v := 2 * (E * G ^ 2)
  countWhere (fun A : Finset (Fin v) => v - A.card ≤ errorCap)

noncomputable def reciprocalWindowCount (G E l errorCap : Nat) : Nat :=
  reciprocalAgreementCount G E errorCap * 2 ^ (l - 2 * (E * G ^ 2))

/-- The actual count on agreement sets satisfies the dyadic tail once the
integer error cap implies the required signed score. -/
theorem reciprocal_agreement_count_dyadic (G H E errorCap : Nat) (hG : G = 8 * H) (hH : 0 < H)
    (hError : errorCap + E * G ≤ E * G ^ 2) :
    reciprocalAgreementCount G E errorCap * 2 ^ E ≤ 2 ^ (2 * (E * G ^ 2)) := by
  let F := E * G ^ 2
  let gain := E * G
  let v := 2 * F
  let a := (G + 1) ^ 2
  let b := G ^ 2
  let cut := fun k : Nat => v - k ≤ errorCap
  apply reciprocal_dyadic_count_from_weight G H E _ hG hH
  change countWhere (fun A : Finset (Fin v) => cut A.card) * reciprocalThreshold G F gain ≤
    (a + b) ^ v
  apply nat_weighted_agreement_count_le cut a b (reciprocalThreshold G F gain)
  intro A hA
  have hSize : A.card ≤ v := by simpa only [Fintype.card_fin] using Finset.card_le_univ A
  change v - A.card ≤ errorCap at hA
  have hBound : F + gain ≤ A.card := by dsimp only [v, F, gain] at hA ⊢; omega
  have hGain : gain ≤ F := by dsimp only [F, gain]; omega
  exact reciprocal_weight_threshold_mono G F gain A.card hGain hBound hSize

/-- Every fixed guess, with any embedding of its distinct positions,
has this same count including the unused positions in the full window. -/
theorem reciprocal_window_count_exact {l v : Nat} (g : Guess l v) (G E errorCap : Nat)
    (hV : v = 2 * (E * G ^ 2)) :
    countWhere (fun w : Bits l => g.disagreements w ≤ errorCap) =
      reciprocalWindowCount G E l errorCap := by
  subst v
  let v := 2 * (E * G ^ 2)
  let cut := fun k : Nat => v - k ≤ errorCap
  have hEvents (w : Bits l) : g.disagreements w ≤ errorCap ↔ cut (v - g.disagreements w) := by
    have hDisc : g.disagreements w ≤ v := by
      unfold Guess.disagreements
      calc
        _ ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_filter_le _ _
        _ = _ := by rw [Finset.card_univ, Fintype.card_fin]
    change g.disagreements w ≤ errorCap ↔ v - (v - g.disagreements w) ≤ errorCap
    omega
  calc
    _ = countWhere (fun w : Bits l => cut (v - g.disagreements w)) := countWhere_congr hEvents
    _ = _ := count_guess_agreements g cut

/-- The local dyadic hypothesis for the actual window-list union, with
one common count for every guess. This is a finite source-aligned
specialization, not a theorem for arbitrary real bias. -/
theorem reciprocal_full_window_count_dyadic (G H E l errorCap : Nat)
    (hG : G = 8 * H) (hH : 0 < H) (hError : errorCap + E * G ≤ E * G ^ 2)
    (hWidth : 2 * (E * G ^ 2) ≤ l) :
    reciprocalWindowCount G E l errorCap * 2 ^ E ≤ 2 ^ l := by
  let v := 2 * (E * G ^ 2)
  have hCount : reciprocalAgreementCount G E errorCap * 2 ^ E ≤ 2 ^ v :=
    reciprocal_agreement_count_dyadic G H E errorCap hG hH hError
  calc
    _ = (reciprocalAgreementCount G E errorCap * 2 ^ E) * 2 ^ (l - v) := by
      change (reciprocalAgreementCount G E errorCap * 2 ^ (l - v)) * 2 ^ E =
        (reciprocalAgreementCount G E errorCap * 2 ^ E) * 2 ^ (l - v)
      exact Nat.mul_right_comm _ _ _
    _ ≤ 2 ^ v * 2 ^ (l - v) := Nat.mul_le_mul_right _ hCount
    _ = _ := by rw [← Nat.pow_add 2 v (l - v), Nat.add_sub_of_le hWidth]

end TwoTapes.WindowList
