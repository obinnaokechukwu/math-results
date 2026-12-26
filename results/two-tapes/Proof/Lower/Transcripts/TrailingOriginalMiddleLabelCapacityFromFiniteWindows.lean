module

public import TrailingOriginalMiddleLabelCapacityFromList
public import CoreWindowToFiniteMatch

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.BalancedRateWindows TwoTapes.WindowList

/-- Carry the original finite window-list exclusion back through the
literal core string decoder at the same canonical scale. In a
populated forbidden list the first actual match itself proves the
description length, so no condition on absent or rejected packets is
added. The same packet is shared across the whole parent-label vector. -/
theorem trailing_original_middle_label_capacity_at_finite_scale
    {κ N r p : Nat} {Finer : Type} {scales : Finset Nat}
    (cut : Cutoffs scales) (decode : TwoTapes.DecoderWindowCore.Decoder κ)
    (m : ↥scales) (a scale j : Nat)
    (before base : Fin κ → Nat) (words : Fin κ → Fin N → Bool)
    (family : Option (Fin p → Fin (2 * (4 * a) + 3)) → Option (List Bool))
    (hit : (Fin κ → Fin r) → Finer → Prop)
    (geometry : m.val / 16 = a * scale) (middleLo : a ≤ j) (middleHi : j < 3 * a)
    (listPositive : 0 < cut.listLength)
    (good : ¬ finiteBadData (finiteDecoderFromCore cut decode) words)
    (attaches : ∀ labels finer, hit labels finer → ∃ key desc,
      family key = some desc ∧ ∀ i,
        trailingOriginalMiddleCoordinateMatches decode m.val i desc
          (cut.desc m) (cut.advice m) (cut.errors m) a scale (before i) (base i) j (words i) (labels i)) :
    countWhere (fun labels : Fin κ → Fin r => ∃ finer, hit labels finer) ≤
      ((2 * (4 * a) + 3) ^ p + 1) * cut.listLength ^ κ := by
  refine trailing_original_middle_label_vector_capacity decode m.val (cut.desc m)
    (cut.advice m) (cut.errors m) a scale j cut.listLength before base words family hit geometry
    middleLo middleHi ?_ attaches
  intro _ description i _
  rintro ⟨windows, disjoint, coreAccepted⟩
  let first : Fin cut.listLength := ⟨0, listPositive⟩
  have length : description.length ≤ cut.desc m := (coreAccepted first).1
  let packed := packCoreBits description length
  refine good ⟨m, i, packed, windows, disjoint, ?_⟩
  intro k
  apply (core_matches_iff_finite_accepts cut decode m i packed (words i) (windows k)).mp
  have sameDescription : unpackCoreBits packed = description := unpack_pack_core_bits description length
  rw [sameDescription]
  exact coreAccepted k

end TwoTapes.TrailingInput
