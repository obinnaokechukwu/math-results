module

public import Init

@[expose] public section

namespace TwoTapes.TrailingInput

/-- Two bounded endpoint fields describing a half-open interval. The
same encoding permits an empty interval without storing any symbol. -/
structure TrailingOriginalRelativeInterval (width : Nat) where
  low : Fin (width + 1)
  high : Fin (width + 1)
  ordered : low.val ≤ high.val

def trailingOriginalRelativeIntervalContains {width : Nat}
    (iv : TrailingOriginalRelativeInterval width) (i : Fin width) : Prop :=
  iv.low.val ≤ i.val ∧ i.val < iv.high.val

/-- Exact finite endpoint encoding of a gap-free local mask. This is
the wire geometry used after the actual two scanned intervals are
intersected, not a claim that an arbitrary subset needs only endpoints. -/
theorem trailing_original_gap_free_finite_mask_has_endpoints (width : Nat)
    (keep : Fin width → Bool)
    (noGaps : ∀ a b i : Fin width, keep a = true → keep b = true →
      a.val ≤ i.val → i.val ≤ b.val → keep i = true) :
    ∃ iv : TrailingOriginalRelativeInterval width,
      ∀ i : Fin width, keep i = true ↔ trailingOriginalRelativeIntervalContains iv i := by
  let retained := (List.range width).filter fun n : Nat =>
    if h : n < width then keep ⟨n, h⟩ else false
  have inList (n : Nat) : n ∈ retained ↔ ∃ bound : n < width, keep ⟨n, bound⟩ = true := by
    change n ∈ (List.range width).filter (fun n : Nat =>
      if h : n < width then keep ⟨n, h⟩ else false) ↔ _
    rw [List.mem_filter]
    constructor
    · rintro ⟨inRange, on⟩
      have bound := List.mem_range.mp inRange
      exact ⟨bound, by simpa only [dite_eq_left bound] using on⟩
    · rintro ⟨bound, on⟩
      exact ⟨List.mem_range.mpr bound, by simpa only [dite_eq_left bound] using on⟩
  cases minResult : retained.min? with
  | none =>
    have emptied : retained = [] := List.min?_eq_none_iff.mp minResult
    refine ⟨⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, Nat.le_refl _⟩, ?_⟩
    intro i
    constructor
    · intro on
      have bad := (inList i.val).mpr ⟨i.isLt, on⟩
      rw [emptied] at bad
      simp at bad
    · intro impossible
      exact False.elim (Nat.not_lt_zero _ impossible.2)
  | some low =>
    obtain ⟨lowIn, minLe⟩ := List.min?_eq_some_iff.mp minResult
    cases maxResult : retained.max? with
    | none =>
      have emptied : retained = [] := List.max?_eq_none_iff.mp maxResult
      rw [emptied] at lowIn
      simp at lowIn
    | some high =>
      obtain ⟨highIn, leMax⟩ := List.max?_eq_some_iff.mp maxResult
      obtain ⟨lowBound, lowOn⟩ := (inList low).mp lowIn
      obtain ⟨highBound, highOn⟩ := (inList high).mp highIn
      let iv : TrailingOriginalRelativeInterval width :=
        ⟨⟨low, Nat.lt_trans lowBound (Nat.lt_succ_self _)⟩,
          ⟨high + 1, Nat.succ_lt_succ highBound⟩,
          Nat.le_trans (minLe high highIn) (Nat.le_succ _)⟩
      refine ⟨iv, ?_⟩
      intro i
      change keep i = true ↔ low ≤ i.val ∧ i.val < high + 1
      constructor
      · intro on
        have inSupport := (inList i.val).mpr ⟨i.isLt, on⟩
        exact ⟨minLe _ inSupport, Nat.lt_succ_of_le (leMax _ inSupport)⟩
      · rintro ⟨first, last⟩
        exact noGaps ⟨low, lowBound⟩ ⟨high, highBound⟩ i lowOn highOn first (Nat.le_of_lt_succ last)

end TwoTapes.TrailingInput
