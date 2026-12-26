module

public import StagedParentLocationCore
public import ReplyCutResourceCore

@[expose] public section

/-! The lower-bound resource indices and source label-tree paths are the same tree. -/

namespace TwoTapes.StagedDecoder

open TwoTapes.BalancedRateWindows
open TwoTapes.ReplyCutResource

/-- Decode an actual base-b rank at a fixed depth, most significant
digit first. The leaf span below the marked parent is not chosen freely. -/
def rateLocationOfRank (half target : Nat) (hb : 0 < 2 * half) :
    (above : Nat) → Fin ((2 * half) ^ above) → FixedRateLocation half target (target + above)
  | 0, _ => .here
  | above + 1, position =>
    let stride := (2 * half) ^ above
    have hStride : 0 < stride := Nat.pow_pos hb
    have hVal : position.val < (2 * half) * stride := by
      change position.val < (2 * half) * (2 * half) ^ above
      rw [Nat.mul_comm (2 * half) ((2 * half) ^ above), ← Nat.pow_succ]
      exact position.isLt
    let digit : Fin (2 * half) := ⟨position.val / stride, (Nat.div_lt_iff_lt_mul hStride).mpr hVal⟩
    let inner : Fin ((2 * half) ^ above) := ⟨position.val % stride, Nat.mod_lt _ hStride⟩
    .child digit (rateLocationOfRank half target hb above inner)

/-- The rank denotes its literal initial leaf multiplicity under this
source path. The conversion has no dependence on the sampled labels. -/
theorem rate_location_rank_leading_leaves (half target : Nat) (hb : 0 < 2 * half)
    (above : Nat) (position : Fin ((2 * half) ^ above)) :
    locationLeadingLeaves (rateLocationOfRank half target hb above position) =
      position.val * (2 * half) ^ target := by
  induction above with
  | zero =>
    have h : position.val < 1 := by simpa only [Nat.pow_zero] using position.isLt
    have hZero : position.val = 0 := by omega
    simp only [rateLocationOfRank, locationLeadingLeaves, hZero, Nat.zero_mul]
  | succ above ih =>
    let stride := (2 * half) ^ above
    let inner : Fin ((2 * half) ^ above) := ⟨position.val % stride, Nat.mod_lt _ (Nat.pow_pos hb)⟩
    change position.val / stride * (2 * half) ^ (target + above) +
      locationLeadingLeaves (rateLocationOfRank half target hb above inner) = position.val * (2 * half) ^ target
    rw [ih inner, Nat.pow_add (2 * half) target above]
    change position.val / stride * ((2 * half) ^ target * stride) +
      (position.val % stride) * (2 * half) ^ target = position.val * (2 * half) ^ target
    calc
      _ = (position.val / stride * stride + position.val % stride) * (2 * half) ^ target := by
        rw [Nat.add_mul]
        ac_rfl
      _ = _ := by rw [Nat.div_add_mod']

def castRateRoot {half target oldHeight newHeight : Nat} (h : oldHeight = newHeight)
    (loc : FixedRateLocation half target oldHeight) : FixedRateLocation half target newHeight := h ▸ loc

private theorem cast_rate_root_preserves_leading {half target oldHeight newHeight : Nat}
    (h : oldHeight = newHeight) (loc : FixedRateLocation half target oldHeight) :
    locationLeadingLeaves (castRateRoot h loc) = locationLeadingLeaves loc := by
  cases h
  rfl

def rateChildDepth {b H : Nat} (v : Parent b H) : Nat := H - (v.1.val + 1)

def actualRateParentLocation (half H : Nat) (hb : 0 < 2 * half) (v : Parent (2 * half) H) :
    FixedRateLocation half (rateChildDepth v + 1) H :=
  castRateRoot (by have h := v.1.isLt; unfold rateChildDepth; omega)
    (rateLocationOfRank half (rateChildDepth v + 1) hb v.1.val v.2)

theorem actual_rate_parent_leading_leaves (half H : Nat) (hb : 0 < 2 * half) (v : Parent (2 * half) H) :
    locationLeadingLeaves (actualRateParentLocation half H hb v) =
      v.2.val * (2 * half) ^ (rateChildDepth v + 1) := by
  unfold actualRateParentLocation
  rw [cast_rate_root_preserves_leading]
  exact rate_location_rank_leading_leaves half (rateChildDepth v + 1) hb v.1.val v.2

/-- Both the real source parent and its child start at exactly the
chronological resource ledger's slots; the true child span is the same
width used by fixed-outside label geometry and the overlap debit. -/
theorem actual_rate_parent_and_child_chronology (half H leaf : Nat) (hb : 0 < 2 * half)
    (v : Parent (2 * half) H) (j : Fin (2 * half)) :
    let loc := actualRateParentLocation half H hb v
    let d := rateChildDepth v
    let m := childWidth (2 * half) H leaf v.1
    locationLeadingLeaves loc * leaf = parentStart (2 * half) H leaf 0 v ∧
    (locationLeadingLeaves loc + j.val * (2 * half) ^ d) * leaf =
      parentStart (2 * half) H leaf 0 v + j.val * m ∧
    leaf * (2 * half) ^ d = m := by
  have hPar : locationLeadingLeaves (actualRateParentLocation half H hb v) * leaf =
      parentStart (2 * half) H leaf 0 v := by
    rw [actual_rate_parent_leading_leaves]
    change v.2.val * (2 * half) ^ (rateChildDepth v + 1) * leaf =
      0 + v.2.val * ((2 * half) * ((2 * half) ^ rateChildDepth v * leaf))
    rw [Nat.zero_add, Nat.pow_succ]
    ac_rfl
  refine ⟨hPar, ?_, ?_⟩
  · rw [Nat.add_mul, hPar]
    change parentStart (2 * half) H leaf 0 v + j.val * (2 * half) ^ rateChildDepth v * leaf =
      parentStart (2 * half) H leaf 0 v + j.val * ((2 * half) ^ rateChildDepth v * leaf)
    rw [Nat.mul_assoc]
  · exact Nat.mul_comm _ _

/-- Every such physical child cut ends inside the true total query phase.
No statement about the simulator's runtime is needed for this fact. -/
theorem actual_rate_child_end_fits_query {b H : Nat} (leaf : Nat) (v : Parent b H) (j : Fin b) :
    parentStart b H leaf 0 v + j.val * childWidth b H leaf v.1 + childWidth b H leaf v.1 ≤ b ^ H * leaf := by
  let m := childWidth b H leaf v.1
  let lo := parentStart b H leaf 0 v
  have hParent : lo + b * m ≤ b ^ H * leaf := by
    change (0 + v.2.val * (b * m)) + b * m ≤ b ^ H * leaf
    rw [Nat.zero_add, ← Nat.succ_mul]
    calc
      _ ≤ b ^ v.1.val * (b * m) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt v.2.isLt)
      _ = _ := exact_level_query_width b H leaf v.1
  have hSlot : j.val + 1 ≤ b := Nat.succ_le_of_lt j.isLt
  calc
    _ = lo + (j.val + 1) * m := by rw [Nat.succ_mul, Nat.add_assoc]
    _ ≤ lo + b * m := Nat.add_le_add_left (Nat.mul_le_mul_right _ hSlot) _
    _ ≤ _ := hParent

end TwoTapes.StagedDecoder
