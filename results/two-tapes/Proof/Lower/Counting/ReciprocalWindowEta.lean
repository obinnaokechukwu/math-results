module

public import WindowListDyadicEta

import DyadicSignFiniteTail

@[expose] public section

/-! The actual exceptional data set has small finite measure in the dyadic regime. -/

namespace TwoTapes.WindowList

/-- The paper's literal integer cutoffs at gamma=1/G and alpha=1/(512G^2).
At v=2E G² this is its exact real error cutoff, already an integer. -/
def reciprocalDyadicCutoffs (scales : Finset Nat) (D C c1 G : Nat)
    (E : ↥scales → Nat) : Cutoffs scales where
  desc m := c1 * D * m.val
  advice m := m.val / (512 * G ^ 2)
  errors m := E m * G ^ 2 - E m * G
  listLength := C * D

theorem reciprocal_data_space_card (κ S : Nat) :
    Fintype.card (Fin κ → Bits (2 ^ S)) = 2 ^ (κ * 2 ^ S) := by
  change Fintype.card (Fin κ → Fin (2 ^ S) → Bool) = _
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    ← Nat.pow_mul 2 (2 ^ S) κ, Nat.mul_comm (2 ^ S) κ]

/-- The genuine exceptional event has fraction at most
kappa*S*2^(1-2D*mMin) in the original full uniform data space.
Written over Nat, this is the exact cross-multiplied inequality.
The hypothesis on scales is the dyadic divisibility regime; no
single-guess probability inequality is taken as an assumption. -/
theorem reciprocal_window_exceptional_data_bound {κ : Nat} {scales : Finset Nat}
    (S D mMin c1 C G H : Nat) (E : ↥scales → Nat)
    (decode : FiniteDecoder κ (reciprocalDyadicCutoffs scales D C c1 G E))
    (hκ : 0 < κ) (hG : G = 8 * H) (hH : 0 < H)
    (hCard : scales.card ≤ S)
    (hList : (c1 + 2) * (512 * G ^ 2) ≤ C)
    (hMin : ∀ m : ↥scales, mMin ≤ m.val)
    (hScale : ∀ m : ↥scales, (512 * G ^ 2) * (S + 1) ≤ m.val)
    (hGranular : ∀ m : ↥scales, m.val = 64 * (2 * (E m * G ^ 2))) :
    countWhere (finiteBadData (N := 2 ^ S) decode) * 2 ^ (2 * D * mMin) ≤
      κ * S * 2 ^ (κ * 2 ^ S + 1) := by
  let den := 512 * G ^ 2
  let c := reciprocalDyadicCutoffs scales D C c1 G E
  have hGpos : 0 < G := by rw [hG]; omega
  have hDen : 0 < den := Nat.mul_pos (by decide) (Nat.pow_pos hGpos)
  let q (m : ↥scales) := reciprocalWindowCount G (E m) (m.val / 16) (c.errors m)
  have hV (m : ↥scales) : m.val / 64 = 2 * (E m * G ^ 2) := by
    rw [hGranular m, Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
  have hAdvice (m : ↥scales) : den * c.advice m ≤ 1 * m.val := by
    change den * (m.val / den) ≤ 1 * m.val
    rw [Nat.mul_comm den (m.val / den), Nat.one_mul]
    exact Nat.div_mul_le_self _ _
  have hTailCut (m : ↥scales) : 4 * 1 * m.val ≤ den * E m := by
    calc
      _ = 4 * (64 * (2 * (E m * G ^ 2))) := by rw [Nat.mul_one, hGranular m]
      _ = (4 * 64 * 2) * (E m * G ^ 2) := by ac_rfl
      _ = (512 * G ^ 2) * E m := by
        change 512 * (E m * G ^ 2) = (512 * G ^ 2) * E m
        ac_rfl
      _ ≤ den * E m := Nat.le_refl _
  have hError (m : ↥scales) : c.errors m + E m * G ≤ E m * G ^ 2 := by
    have hUnit : G ≤ G ^ 2 := by
      rw [Nat.pow_two]
      calc
        _ = G * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left G hGpos
    exact Nat.le_of_eq (Nat.sub_add_cancel (Nat.mul_le_mul_left (E m) hUnit))
  have hDyadic (m : ↥scales) : q m * 2 ^ E m ≤ 2 ^ (m.val / 16) := by
    have hWidth : 2 * (E m * G ^ 2) ≤ m.val / 16 := by
      rw [← hV]
      omega
    exact reciprocal_full_window_count_dyadic G H (E m) (m.val / 16) (c.errors m)
      hG hH (hError m) hWidth
  have hTail (m : ↥scales) (g : Guess (m.val / 16) (m.val / 64)) :
      countWhere (fun w => g.disagreements w ≤ c.errors m) ≤ q m :=
    Nat.le_of_eq (reciprocal_window_count_exact g G (E m) (c.errors m) (hV m))
  exact finite_bad_data_dyadic_eta c decode S D mMin c1 C 1 den q E hκ hDen hCard rfl
    (by simpa only [Nat.mul_one] using hList) hMin (fun _ => Nat.le_refl _)
    (fun m => by simpa only [Nat.one_mul] using hScale m) hAdvice hTailCut hDyadic hTail

end TwoTapes.WindowList
