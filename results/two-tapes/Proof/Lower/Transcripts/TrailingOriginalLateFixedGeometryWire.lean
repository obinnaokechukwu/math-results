module

public import TrailingOriginalLateNaturalFieldWire
public import TrailingOriginalFiniteIntervalEndpoints

@[expose] public section

namespace TwoTapes.TrailingInput

/-- Exactly the charged numeric geometry of the actual after-first
branch. The absolute selected output cut is encoded, while all tape
addresses are relative. A low=high interval needs no additional flag. -/
structure TrailingOriginalLateWireGeometry (p T stripWidth : Nat) where
  lo : Fin (T + 1)
  cursor : Fin (T + 1)
  heads : Fin p → Fin stripWidth
  intervals : Fin p → TrailingOriginalRelativeInterval stripWidth

def originalLateTwoScalars {p T width : Nat} (g : TrailingOriginalLateWireGeometry p T width) :
    Fin 2 → Nat :=
  Fin.cases g.lo.val (fun _ => g.cursor.val)

def trailingOriginalWriteLateWireGeometry {p T width : Nat}
    (w : Nat) (g : TrailingOriginalLateWireGeometry p T width) : List Bool :=
  trailingOriginalWriteNatFields w (originalLateTwoScalars g) ++
    trailingOriginalWriteNatFields w (fun i => (g.heads i).val) ++
    trailingOriginalWriteNatFields w (fun i => (g.intervals i).low.val) ++
    trailingOriginalWriteNatFields w (fun i => (g.intervals i).high.val)

noncomputable def trailingOriginalReadLateWireGeometry (p T width w : Nat) (bits : List Bool) :
    Option (TrailingOriginalLateWireGeometry p T width × List Bool) := by
  classical
  exact (trailingOriginalReadNatFields w 2 bits).bind fun base =>
    (trailingOriginalReadNatFields w p base.2).bind fun heads =>
      (trailingOriginalReadNatFields w p heads.2).bind fun lower =>
        (trailingOriginalReadNatFields w p lower.2).bind fun upper =>
          if limits : base.1 0 < T + 1 ∧ base.1 1 < T + 1 ∧
              (∀ i, heads.1 i < width ∧ lower.1 i ≤ upper.1 i ∧ upper.1 i < width + 1) then
            let iv (i : Fin p) : TrailingOriginalRelativeInterval width :=
              ⟨⟨lower.1 i, Nat.lt_of_le_of_lt (limits.2.2 i).2.1 (limits.2.2 i).2.2⟩,
                ⟨upper.1 i, (limits.2.2 i).2.2⟩, (limits.2.2 i).2.1⟩
            some (⟨⟨base.1 0, limits.1⟩, ⟨base.1 1, limits.2.1⟩,
              fun i => ⟨heads.1 i, (limits.2.2 i).1⟩, iv⟩, upper.2)
          else none


theorem trailing_original_late_wire_geometry_bit_length {p T width : Nat}
    (w : Nat) (g : TrailingOriginalLateWireGeometry p T width) :
    (trailingOriginalWriteLateWireGeometry w g).length = (3 * p + 2) * w := by
  simp only [trailingOriginalWriteLateWireGeometry, List.length_append,
    trailing_original_nat_fields_bit_length]
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem trailing_original_late_wire_geometry_roundtrip {p T width : Nat}
    (w : Nat) (g : TrailingOriginalLateWireGeometry p T width)
    (loFits : g.lo.val < 2 ^ w) (cursorFits : g.cursor.val < 2 ^ w)
    (headsFit : ∀ i, (g.heads i).val < 2 ^ w)
    (endsFit : ∀ i, (g.intervals i).low.val < 2 ^ w ∧ (g.intervals i).high.val < 2 ^ w)
    (tail : List Bool) :
    trailingOriginalReadLateWireGeometry p T width w (trailingOriginalWriteLateWireGeometry w g ++ tail) =
      some (g, tail) := by
  let a := trailingOriginalWriteNatFields w (originalLateTwoScalars g)
  let h (i : Fin p) := (g.heads i).val
  let l (i : Fin p) := (g.intervals i).low.val
  let u (i : Fin p) := (g.intervals i).high.val
  let last := trailingOriginalWriteNatFields w u ++ tail
  let middle := trailingOriginalWriteNatFields w l ++ last
  let rest := trailingOriginalWriteNatFields w h ++ middle
  have scalarFits : ∀ i, originalLateTwoScalars g i < 2 ^ w := by
    intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact loFits
    · exact cursorFits
  have parsedBase : trailingOriginalReadNatFields w 2 (a ++ rest) =
      some (originalLateTwoScalars g, rest) :=
    trailing_original_nat_fields_wire_roundtrip w (originalLateTwoScalars g) scalarFits rest
  have parsedHeads : trailingOriginalReadNatFields w p rest = some (h, middle) :=
    trailing_original_nat_fields_wire_roundtrip w h headsFit middle
  have parsedLow : trailingOriginalReadNatFields w p middle = some (l, last) :=
    trailing_original_nat_fields_wire_roundtrip w l (fun i => (endsFit i).1) last
  have parsedHigh : trailingOriginalReadNatFields w p last = some (u, tail) :=
    trailing_original_nat_fields_wire_roundtrip w u (fun i => (endsFit i).2) tail
  have valid : originalLateTwoScalars g 0 < T + 1 ∧ originalLateTwoScalars g 1 < T + 1 ∧
      (∀ i, h i < width ∧ l i ≤ u i ∧ u i < width + 1) :=
    ⟨g.lo.isLt, g.cursor.isLt, fun i => ⟨(g.heads i).isLt, (g.intervals i).ordered,
      (g.intervals i).high.isLt⟩⟩
  have intervalExt (x y : TrailingOriginalRelativeInterval width)
      (low : x.low = y.low) (high : x.high = y.high) : x = y := by
    cases x
    cases y
    cases low
    cases high
    rfl
  have geometryExt (x y : TrailingOriginalLateWireGeometry p T width)
      (lo : x.lo = y.lo) (cursor : x.cursor = y.cursor)
      (heads : x.heads = y.heads) (intervals : x.intervals = y.intervals) : x = y := by
    cases x
    cases y
    cases lo
    cases cursor
    cases heads
    cases intervals
    rfl
  rw [show trailingOriginalWriteLateWireGeometry w g ++ tail = a ++ rest by
    simp only [trailingOriginalWriteLateWireGeometry, List.append_assoc]
    rfl]
  simp only [trailingOriginalReadLateWireGeometry, parsedBase, parsedHeads, parsedLow, parsedHigh,
    Option.bind_some, dite_eq_left valid]
  apply congrArg (fun geometry : TrailingOriginalLateWireGeometry p T width => some (geometry, tail))
  apply geometryExt
  · exact Fin.ext rfl
  · exact Fin.ext rfl
  · funext i
    exact Fin.ext rfl
  · funext i
    apply intervalExt
    · exact Fin.ext rfl
    · exact Fin.ext rfl

end TwoTapes.TrailingInput
