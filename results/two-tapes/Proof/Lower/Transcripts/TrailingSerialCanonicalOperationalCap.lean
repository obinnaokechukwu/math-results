module

public import TrailingSerialOperationalUniformCountOn
public import TrailingOriginalSerialFiniteCorrectRate

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube

/-- The operational classifier is exactly the tracked original correct-at-cap
Boolean, regardless of which instance implements decidability. -/
theorem literalSerialCorrectAtCapWord_eq_original
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply)
    (K : Nat) (w : List Bool) :
    literalSerialCorrectAtCapWord M t K w =
      originalSerialCorrectAtCapBit M t.source t.ordinal K t.start t.truth w := by
  exact (trailing_original_serial_correct_cap_bit_eq_literal M t.source t.ordinal K t.start t.truth w).symm

theorem original_countOn_cross_exists_uniform_cap
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (tests : List (SerialCorrectTest p Q Cmd Sym Reply))
    (num den minCap : Nat) (hd : 0 < den)
    (observed : ∀ t ∈ tests, ∃ K, num*2^K < countOn
      (originalSerialCorrectAtCapBit M t.source t.ordinal K t.start t.truth) (words K) * den) :
    ∃ L, minCap ≤ L ∧ ∀ t ∈ tests, num*2^L < countOn
      (originalSerialCorrectAtCapBit M t.source t.ordinal L t.start t.truth) (words L) * den := by
  have alias (t : SerialCorrectTest p Q Cmd Sym Reply) (K : Nat) :
      literalSerialCorrectAtCapWord M t K =
        originalSerialCorrectAtCapBit M t.source t.ordinal K t.start t.truth :=
    funext (literalSerialCorrectAtCapWord_eq_original M t K)
  simpa only [alias] using literal_countOn_cross_exists_uniform_cap M tests num den minCap hd
    (by simpa only [alias] using observed)

end TwoTapes.TrailingInput
