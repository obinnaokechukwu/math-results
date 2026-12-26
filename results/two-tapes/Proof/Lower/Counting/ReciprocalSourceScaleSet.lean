module

public import ReciprocalWindowEta
public import ReciprocalScaleGeometry
public import CoreWindowToFiniteMatch

@[expose] public section

/-! Source-scale set and exact dyadic η with separate description/list coefficients. -/

namespace TwoTapes.WindowList

open TwoTapes
open TwoTapes.FixedGridRareArithmetic

def sourceChildScale (p DExp leafExp level : Nat) : Nat :=
  2 ^ leafExp * branching p (2 ^ DExp) ^ level

def reciprocalSourceScales (p DExp leafExp H : Nat) : Finset Nat :=
  (Finset.range H).image (sourceChildScale p DExp leafExp)

def reciprocalSourceBlocks (g m : Nat) : Nat := m / (128 * (2 ^ g) ^ 2)

def actualDescriptionCoefficient (p β : Nat) : Nat := 4 * p * β + (p + 1) + 4

def actualReciprocalListCoefficient (p β g : Nat) : Nat :=
  (actualDescriptionCoefficient p β + 2) * (512 * (2 ^ g) ^ 2)

def actualReciprocalRareDenominator (g : Nat) : Nat := 4 * (2 ^ g - 1)

def reciprocalSourceCutoffs (p β DExp leafExp H g : Nat) : Cutoffs (reciprocalSourceScales p DExp leafExp H) :=
  reciprocalDyadicCutoffs (reciprocalSourceScales p DExp leafExp H) (2 ^ DExp)
    (actualReciprocalListCoefficient p β g) (actualDescriptionCoefficient p β) (2 ^ g)
    (fun m => reciprocalSourceBlocks g m.val)

/-- The set contains the exact child length at every legal parent depth.
The power exponent ranges from zero (leaf children) to H−1. -/
def sourceScaleAtParentDepth (p DExp leafExp H : Nat) (depth : Fin H) :
    ↥(reciprocalSourceScales p DExp leafExp H) :=
  ⟨sourceChildScale p DExp leafExp (H - (depth.val + 1)), by
    unfold reciprocalSourceScales
    apply Finset.mem_image_of_mem
    apply Finset.mem_range.mpr
    have h := depth.isLt
    omega⟩

theorem reciprocal_source_scale_count_le (p DExp leafExp H : Nat) :
    (reciprocalSourceScales p DExp leafExp H).card ≤ H := by
  unfold reciprocalSourceScales
  simpa only [Finset.card_range] using (Finset.card_image_le (s := Finset.range H)
    (f := sourceChildScale p DExp leafExp))

/-- Uniform exact support of every listed threshold. The block count is
read from the scale itself, not from an arbitrary witness that could disagree
between an actual decoder query and the same value in the η event. -/
theorem reciprocal_source_scales_exact_granularity (p DExp leafExp H S g : Nat)
    (hGranular : 7 + 2 * g ≤ leafExp) (hLeaf : S / 2 ≤ leafExp) (hHalf : 4 ≤ S / 2)
    (hLarge : 3 * (512 * (2 ^ g) ^ 2) ≤ S / 2)
    (m : ↥(reciprocalSourceScales p DExp leafExp H)) :
    2 ^ leafExp ≤ m.val ∧ (512 * (2 ^ g) ^ 2) * (S + 1) ≤ m.val ∧
    m.val = 64 * (2 * (reciprocalSourceBlocks g m.val * (2 ^ g) ^ 2)) := by
  have hm : m.val ∈ (Finset.range H).image (sourceChildScale p DExp leafExp) := m.property
  obtain ⟨level, _hLevel, hv⟩ := Finset.mem_image.mp hm
  have hReady := actual_source_scale_reciprocal_ready p leafExp DExp level S g hGranular hLeaf hHalf hLarge
  change 2 ^ leafExp ≤ sourceChildScale p DExp leafExp level ∧
    (512 * (2 ^ g) ^ 2) * (S + 1) ≤ sourceChildScale p DExp leafExp level ∧
    sourceChildScale p DExp leafExp level =
      64 * (2 * (reciprocalLevelBlocks g (exactSourceScaleExp p leafExp DExp level) * (2 ^ g) ^ 2)) at hReady
  rw [hv] at hReady
  let E := reciprocalLevelBlocks g (exactSourceScaleExp p leafExp DExp level)
  have hExact : m.val = (128 * (2 ^ g) ^ 2) * E := by
    calc
      _ = 64 * (2 * (E * (2 ^ g) ^ 2)) := hReady.2.2
      _ = _ := by
        rw [show (128 : Nat) = 64 * 2 from rfl]
        ac_rfl
  have hDen : 0 < 128 * (2 ^ g) ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hE : reciprocalSourceBlocks g m.val = E := by
    unfold reciprocalSourceBlocks
    rw [hExact, Nat.mul_div_cancel_left _ hDen]
  exact ⟨hReady.1, hReady.2.1, by rw [hE]; exact hReady.2.2⟩

/-- The exceptional count is now supplied by the exact finite dyadic
kernel theorem for the very same defined cutoff and any raw core decoder.
No separate weighted-tail, matching, or eta-count assumption is left here. -/
theorem reciprocal_source_scales_exceptional_eta {κ : Nat}
    (p β DExp leafExp H S g : Nat) (raw : DecoderWindowCore.Decoder κ)
    (hκ : 0 < κ) (hg : 3 ≤ g) (hH : H ≤ S) (hGranular : 7 + 2 * g ≤ leafExp)
    (hLeaf : S / 2 ≤ leafExp) (hHalf : 4 ≤ S / 2) (hLarge : 3 * (512 * (2 ^ g) ^ 2) ≤ S / 2) :
    countWhere (finiteBadData (N := 2 ^ S) (finiteDecoderFromCore (reciprocalSourceCutoffs p β DExp leafExp H g) raw)) *
      2 ^ (2 * (2 ^ DExp) * (2 ^ leafExp)) ≤ κ * S * 2 ^ (κ * 2 ^ S + 1) := by
  have hEight := reciprocal_dyadic_multiple_of_eight g hg
  have hScale m := reciprocal_source_scales_exact_granularity p DExp leafExp H S g hGranular hLeaf hHalf hLarge m
  have hCard := Nat.le_trans (reciprocal_source_scale_count_le p DExp leafExp H) hH
  exact reciprocal_window_exceptional_data_bound S (2 ^ DExp) (2 ^ leafExp) (actualDescriptionCoefficient p β)
    (actualReciprocalListCoefficient p β g) (2 ^ g) (2 ^ (g - 3)) (fun m => reciprocalSourceBlocks g m.val)
    (finiteDecoderFromCore (reciprocalSourceCutoffs p β DExp leafExp H g) raw)
    hκ hEight.1 hEight.2 hCard (Nat.le_refl _) (fun m => (hScale m).1) (fun m => (hScale m).2.1)
    (fun m => (hScale m).2.2)

end TwoTapes.WindowList
