module

public import ReciprocalSourceScaleSet

@[expose] public section

namespace TwoTapes.WindowList

open TwoTapes.FixedGridRareArithmetic

/-- The one extra actual early description is paid without changing
C or the physical branching and label radius. -/
theorem trailing_original_two_mode_packet_capacity_margin
    (p D C rare : Nat) (hD : 0 < D)
    (threshold : (4 * rare) * fixedGridConstant p C ≤ D) :
    (2 * rare) * (((2 * branching p D + 3) ^ p + 1) * (C * D) ^ (p + 1)) ≤
      labelRadius p D ^ (p + 1) := by
  let choices := (2 * branching p D + 3) ^ p
  let perKey := (C * D) ^ (p + 1)
  have one : 1 ≤ choices := Nat.one_le_pow _ _ (by omega)
  have added : choices + 1 ≤ 2 * choices := by omega
  have basePaid := fixed_grid_uniform_eventually_small p D C (choices * perKey)
    1 (4 * rare) hD (by decide) (Nat.le_refl _) threshold
  change (2 * rare) * ((choices + 1) * perKey) ≤ labelRadius p D ^ (p + 1)
  calc
    _ ≤ (2 * rare) * ((2 * choices) * perKey) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ added)
    _ = (4 * rare) * (choices * perKey) := by
      rw [show (4 : Nat) = 2 * 2 from rfl]
      ac_rfl
    _ ≤ _ := by simpa only [Nat.one_mul] using basePaid

/-- Actual canonical finite eta and actual two-mode key allowance
each pay half of the exact rare denominator, for this single fixed
raw decoder. This is source-scale arithmetic plus the original
combinatorial eta; no physical hit or expected-time step is supplied. -/
theorem trailing_original_reciprocal_two_mode_margins
    (p β DE le H S g : Nat) (decode : TwoTapes.DecoderWindowCore.Decoder (p + 1))
    (hg : 3 ≤ g) (hH : H ≤ S) (hGranular : 7 + 2 * g ≤ le)
    (hLeaf : S / 2 ≤ le) (hHalf : 4 ≤ S / 2)
    (hEtaScale : 3 * (512 * (2 ^ g) ^ 2) ≤ S / 2)
    (hEtaCut : 6 * (2 * actualReciprocalRareDenominator g) * (p + 1) ≤ S / 2)
    (hListCut : (4 * actualReciprocalRareDenominator g) *
      fixedGridConstant p (actualReciprocalListCoefficient p β g) ≤ 2 ^ DE) :
    let cut := reciprocalSourceCutoffs p β DE le H g
    let D := 2 ^ DE
    let rare := actualReciprocalRareDenominator g
    let bad := finiteBadData (N := 2 ^ S) (finiteDecoderFromCore cut decode)
    (2 * rare) * countWhere bad ≤ Fintype.card (Fin (p + 1) → Bits (2 ^ S)) ∧
      (2 * rare) * (((2 * branching p D + 3) ^ p + 1) * cut.listLength ^ (p + 1)) ≤
        Fintype.card (Fin (p + 1) → Fin (labelRadius p D)) := by
  intro cut D rare bad
  have hD : 0 < D := Nat.pow_pos (by decide)
  have eta := reciprocal_source_scales_exceptional_eta p β DE le H S g decode
    (Nat.succ_pos p) hg hH hGranular hLeaf hHalf hEtaScale
  have leafMin : 2 ^ (S / 2) ≤ 2 ^ le := Nat.pow_le_pow_right (by decide) hLeaf
  constructor
  · rw [reciprocal_data_space_card (p + 1) S]
    exact reciprocal_eta_margin (p + 1) S D (2 ^ le) (2 * rare) (countWhere bad)
      hD hHalf hEtaCut leafMin eta
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact trailing_original_two_mode_packet_capacity_margin p D
      (actualReciprocalListCoefficient p β g) rare hD hListCut

end TwoTapes.WindowList
