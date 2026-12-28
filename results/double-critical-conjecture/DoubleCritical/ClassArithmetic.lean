module

public import Mathlib.Data.Nat.Basic

/-! # Exact deterministic arithmetic of recognition (§6.1).
The finite coloring-class injections and counts are separate; these lemmas
record all numerical thresholds, including strict coverage and missing-bin
contradiction, with no asymptotic or real-number rounding ambiguity. -/

@[expose] public section

namespace DoubleCritical.ClassArithmetic

/-- Small classes contain at most 199 unmarked vertices each; allowing marks
and deleted vertices adds at most 2h. -/
theorem uncovered_le (p h colors ordinaryOutside markedOutside deleted : ℕ)
    (hc : colors ≤ 10*p) (ho : ordinaryOutside ≤ 199*colors)
    (hm : markedOutside ≤ h) (hd : deleted ≤ h) (hh : 2*h ≤ 10*p) :
    ordinaryOutside + markedOutside + deleted ≤ 2000*p := by
  omega

/-- Strict (> s-p/4) coverage is expressed by exact integer inequality. -/
theorem missing_count_lt (p s represented u : ℕ)
    (hr : represented + u = s) (hc : 4*represented + p > 4*s) :
    4*u < p := by omega

/-- Represented a bin class and a surviving-special class account for
disjoint colors. At most u other colors can remain. -/
theorem spare_class_count (p s r u represented special remaining total : ℕ)
    (hr : r ≤ p) (hu : u ≤ s)
    (hrep : s-u ≤ represented) (hsp : p-r ≤ special)
    (hparts : represented+special+remaining ≤ total)
    (ht : total ≤ p+s-r) : remaining ≤ u := by omega

/-- Even allowing one marked witness per missing bin and all h deletions
per bin, at least (q-200-h)u witnesses must lie outside the small classes.
This is exactly the lower count contradicted by the missing-bin condition. -/
theorem forced_foreign_witnesses (q h u small foreign : ℕ)
    (hs : small ≤ 199*u)
    (hcount : (q-1-h)*u ≤ small+foreign) :
    (q-200-h)*u ≤ foreign := by
  have he : q-200-h = q-1-h-199 := by omega
  rw [he, Nat.sub_mul]
  omega

theorem missing_bin_contradiction (q h u small foreign : ℕ)
    (hs : small ≤ 199*u)
    (hcount : (q-1-h)*u ≤ small+foreign)
    (hmissing : foreign < (q-200-h)*u) : False :=
  (Nat.not_lt_of_ge (forced_foreign_witnesses q h u small foreign hs hcount)) hmissing

/-- When no bin is missing, the bin and surviving-special class lower
bounds sum to the displayed upper bound, giving the exact chromatic loss. -/
theorem exact_total_at_no_missing (p s r represented special total : ℕ)
    (hr : r ≤ p) (hrep : s ≤ represented) (hsp : p-r ≤ special)
    (hparts : represented+special ≤ total)
    (ht : total ≤ p+s-r) : total = p+s-r := by omega

end DoubleCritical.ClassArithmetic
