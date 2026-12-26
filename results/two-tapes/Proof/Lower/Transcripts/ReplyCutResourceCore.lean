module

public import TrailingOriginalGrossAccuracyRow

@[expose] public section

/-! Original physical-debit resource core over the already-checked common parent and numeric owners. -/

namespace TwoTapes.ReplyCutResource

structure ReplyCuts (T t : Nat) where
  cut : Nat → Nat
  cut_mono : ∀ {a b}, a ≤ b → cut a ≤ cut b
  cut_zero : cut 0 = 0
  cut_final : cut T = t

theorem sumFin_last {n : Nat} (f : Fin (n + 1) → Nat) :
    sumFin f = sumFin (fun j => f j.castSucc) + f (Fin.last n) := by
  unfold sumFin
  rw [List.ofFn_succ_last, List.sum_append_nat, List.sum_singleton]

def blockTicks {T t : Nat} (r : ReplyCuts T t) (lo width j : Nat) : Nat :=
  r.cut (lo + (j + 1) * width) - r.cut (lo + j * width)

def resourceParentTicks {T t b H : Nat} (r : ReplyCuts T t)
    (n₀ q : Nat) (v : Parent b H) : Nat :=
  r.cut (parentStart b H n₀ q v + b * childWidth b H n₀ v.1) -
    r.cut (parentStart b H n₀ q v)

def resourceBeforeChildTicks {T t b H : Nat} (r : ReplyCuts T t)
    (n₀ q : Nat) (v : Parent b H) (j : Fin b) : Nat :=
  r.cut (parentStart b H n₀ q v + j.val * childWidth b H n₀ v.1) -
    r.cut (parentStart b H n₀ q v)

def resourceChildTicks {T t b H : Nat} (r : ReplyCuts T t)
    (n₀ q : Nat) (v : Parent b H) (j : Fin b) : Nat :=
  blockTicks r (parentStart b H n₀ q v) (childWidth b H n₀ v.1) j.val

theorem before_child_ticks_le_parent_ticks {T t b H : Nat} (r : ReplyCuts T t)
    (n₀ q : Nat) (v : Parent b H) (j : Fin b) :
    resourceBeforeChildTicks r n₀ q v j ≤ resourceParentTicks r n₀ q v := by
  unfold resourceBeforeChildTicks resourceParentTicks
  exact Nat.sub_le_sub_right
    (r.cut_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt j.isLt)) _)) _

theorem sum_equal_block_ticks {T t : Nat} (r : ReplyCuts T t) (lo width n : Nat) :
    sumFin (fun j : Fin n => blockTicks r lo width j.val) =
      r.cut (lo + n * width) - r.cut lo := by
  induction n with
  | zero => simp only [sumFin, List.ofFn_zero, List.sum_nil, Nat.zero_mul, Nat.add_zero, Nat.sub_self]
  | succ n ih =>
    rw [sumFin_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    unfold blockTicks
    have h0 : r.cut lo ≤ r.cut (lo + n * width) := r.cut_mono (Nat.le_add_right _ _)
    have h1 : r.cut (lo + n * width) ≤ r.cut (lo + (n + 1) * width) :=
      r.cut_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
    omega

theorem exact_level_query_width (b H n₀ : Nat) (d : Fin H) :
    b ^ d.val * (b * childWidth b H n₀ d) = b ^ H * n₀ := by
  let u := H - (d.val + 1)
  have h : d.val + 1 + u = H := Nat.add_sub_of_le (Nat.succ_le_of_lt d.isLt)
  change b ^ d.val * (b * (b ^ u * n₀)) = b ^ H * n₀
  calc
    _ = ((b ^ d.val * b) * b ^ u) * n₀ := by ac_rfl
    _ = (b ^ (d.val + 1) * b ^ u) * n₀ := by rw [Nat.pow_succ b d.val]
    _ = b ^ (d.val + 1 + u) * n₀ := by rw [Nat.pow_add b (d.val + 1) u]
    _ = _ := by rw [h]

theorem child_times_partition_parent {T t b H : Nat} (r : ReplyCuts T t)
    (n₀ q : Nat) (v : Parent b H) :
    sumFin (fun j : Fin b => resourceChildTicks r n₀ q v j) = resourceParentTicks r n₀ q v := by
  exact sum_equal_block_ticks r (parentStart b H n₀ q v) (childWidth b H n₀ v.1) b

theorem depth_parent_ticks_at_most_prefix {T t : Nat} (r : ReplyCuts T t)
    (b H n₀ q : Nat) (d : Fin H) (hQuery : q + b ^ H * n₀ ≤ T) :
    sumFin (fun a : Fin (b ^ d.val) => resourceParentTicks r n₀ q (⟨d, a⟩ : Parent b H)) ≤ t := by
  let width := b * childWidth b H n₀ d
  have hSum : sumFin (fun a : Fin (b ^ d.val) =>
      resourceParentTicks r n₀ q (⟨d, a⟩ : Parent b H)) =
      r.cut (q + b ^ d.val * width) - r.cut q := by
    calc
      _ = sumFin (fun a : Fin (b ^ d.val) => blockTicks r q width a.val) := by
        apply congrArg (fun f : Fin (b ^ d.val) → Nat => sumFin f)
        funext a
        change r.cut (q + a.val * width + width) - r.cut (q + a.val * width) =
          r.cut (q + (a.val + 1) * width) - r.cut (q + a.val * width)
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      _ = _ := sum_equal_block_ticks r q width (b ^ d.val)
  have hWidth : b ^ d.val * width = b ^ H * n₀ := exact_level_query_width b H n₀ d
  have hCut : r.cut (q + b ^ d.val * width) ≤ t := by
    rw [hWidth]
    calc
      r.cut (q + b ^ H * n₀) ≤ r.cut T := r.cut_mono hQuery
      _ = t := r.cut_final
  rw [hSum]
  exact Nat.le_trans (Nat.sub_le _ _) hCut

def slowParentSlotsAt {T t : Nat} (r : ReplyCuts T t) (b H n₀ q D : Nat) (d : Fin H) : Nat :=
  let w := b * childWidth b H n₀ d
  sumFin (fun a : Fin (b ^ d.val) =>
    if D * w < resourceParentTicks r n₀ q (⟨d, a⟩ : Parent b H) then w else 0)

def slowChildSlotsAt {T t : Nat} (r : ReplyCuts T t) (b H n₀ q D : Nat) (d : Fin H) : Nat :=
  let w := childWidth b H n₀ d
  sumFin (fun a : Fin (b ^ d.val) => sumFin (fun j : Fin b =>
    if D * w < resourceChildTicks r n₀ q (⟨d, a⟩ : Parent b H) j then w else 0))

theorem resource_slow_slot_bounds_at_depth {T t : Nat} (r : ReplyCuts T t)
    (b H n₀ q D : Nat) (d : Fin H) (hQuery : q + b ^ H * n₀ ≤ T) :
    D * slowParentSlotsAt r b H n₀ q D d ≤ t ∧ D * slowChildSlotsAt r b H n₀ q D d ≤ t := by
  let w := childWidth b H n₀ d
  have hP := depth_parent_ticks_at_most_prefix r b H n₀ q d hQuery
  constructor
  · change D * sumFin (fun a : Fin (b ^ d.val) =>
        if D * (b * w) < resourceParentTicks r n₀ q (⟨d, a⟩ : Parent b H) then b * w else 0) ≤ t
    refine Nat.le_trans ?_ hP
    rw [mul_sumFin]
    apply sumFin_le
    intro a
    by_cases h : D * (b * w) < resourceParentTicks r n₀ q (⟨d, a⟩ : Parent b H)
    · rw [ite_eq_left h]; exact Nat.le_of_lt h
    · rw [ite_eq_right h, Nat.mul_zero]; exact Nat.zero_le _
  · change D * sumFin (fun a : Fin (b ^ d.val) => sumFin (fun j : Fin b =>
        if D * w < resourceChildTicks r n₀ q (⟨d, a⟩ : Parent b H) j then w else 0)) ≤ t
    refine Nat.le_trans ?_ hP
    rw [mul_sumFin]
    apply sumFin_le
    intro a
    rw [mul_sumFin, ← child_times_partition_parent r n₀ q (⟨d, a⟩ : Parent b H)]
    apply sumFin_le
    intro j
    by_cases h : D * w < resourceChildTicks r n₀ q (⟨d, a⟩ : Parent b H) j
    · rw [ite_eq_left h]; exact Nat.le_of_lt h
    · rw [ite_eq_right h, Nat.mul_zero]; exact Nat.zero_le _

theorem resource_slow_slots_all_depths {T t : Nat} (r : ReplyCuts T t)
    (b H n₀ q D : Nat) (hD : 0 < D) (hDepth : H ≤ D) (hQuery : q + b ^ H * n₀ ≤ T) :
    sumFin (fun d : Fin H => slowParentSlotsAt r b H n₀ q D d) +
      sumFin (fun d : Fin H => slowChildSlotsAt r b H n₀ q D d) ≤ 2 * t := by
  have hParent : D * sumFin (fun d : Fin H => slowParentSlotsAt r b H n₀ q D d) ≤ D * t := by
    calc
      _ = sumFin (fun d : Fin H => D * slowParentSlotsAt r b H n₀ q D d) := mul_sumFin _ _
      _ ≤ sumFin (fun _d : Fin H => t) := sumFin_le _ _ fun d =>
        (resource_slow_slot_bounds_at_depth r b H n₀ q D d hQuery).1
      _ = H * t := sumFin_const _ _
      _ ≤ _ := Nat.mul_le_mul_right _ hDepth
  have hChild : D * sumFin (fun d : Fin H => slowChildSlotsAt r b H n₀ q D d) ≤ D * t := by
    calc
      _ = sumFin (fun d : Fin H => D * slowChildSlotsAt r b H n₀ q D d) := mul_sumFin _ _
      _ ≤ sumFin (fun _d : Fin H => t) := sumFin_le _ _ fun d =>
        (resource_slow_slot_bounds_at_depth r b H n₀ q D d hQuery).2
      _ = H * t := sumFin_const _ _
      _ ≤ _ := Nat.mul_le_mul_right _ hDepth
  rw [Nat.two_mul]
  exact Nat.add_le_add (Nat.le_of_mul_le_mul_left hParent hD) (Nat.le_of_mul_le_mul_left hChild hD)

def totalOverlap {b H : Nat} (ρ : Parent b H → Fin b → Nat) : Nat :=
  sumFin (fun d : Fin H => sumFin (fun a : Fin (b ^ d.val) => sumFin (ρ ⟨d, a⟩)))

def excessiveOverlapSlots {b H : Nat} (ρ : Parent b H → Fin b → Nat) (n₀ num den : Nat) : Nat :=
  sumFin (fun d : Fin H => sumFin (fun a : Fin (b ^ d.val) => sumFin (fun j : Fin b =>
    if num * childWidth b H n₀ d < den * ρ ⟨d, a⟩ j then childWidth b H n₀ d else 0)))

/-- Consume the exact once-only overlap budget via an explicit contract.
The separate checked adapter supplies the contract for actual scans. -/
theorem excessive_overlap_slots_charge {b H : Nat} (ρ : Parent b H → Fin b → Nat)
    (p t n₀ num den : Nat) (hOnce : totalOverlap ρ ≤ p * t) :
    num * excessiveOverlapSlots ρ n₀ num den ≤ den * (p * t) := by
  let term (d : Fin H) (a : Fin (b ^ d.val)) (j : Fin b) :=
    if num * childWidth b H n₀ d < den * ρ ⟨d, a⟩ j then childWidth b H n₀ d else 0
  calc
    _ = sumFin (fun d : Fin H => sumFin (fun a : Fin (b ^ d.val) => sumFin (fun j : Fin b =>
      num * term d a j))) := by
      change num * sumFin (fun d : Fin H => sumFin (fun a : Fin (b ^ d.val) => sumFin (term d a))) = _
      simp only [mul_sumFin]
    _ ≤ sumFin (fun d : Fin H => sumFin (fun a : Fin (b ^ d.val) => sumFin (fun j : Fin b =>
      den * ρ ⟨d, a⟩ j))) := by
      apply sumFin_le
      intro d
      apply sumFin_le
      intro a
      apply sumFin_le
      intro j
      by_cases h : num * childWidth b H n₀ d < den * ρ ⟨d, a⟩ j
      · simp only [term, ite_eq_left h]; exact Nat.le_of_lt h
      · simp only [term, ite_eq_right h, Nat.mul_zero]; exact Nat.zero_le _
    _ = den * totalOverlap ρ := by simp only [totalOverlap, mul_sumFin]
    _ ≤ _ := Nat.mul_le_mul_left _ hOnce

def middleChildSlot {b a : Nat} (hArity : b = 4 * a) (j : Fin (2 * a)) : Fin b :=
  ⟨a + j.val, by have h := j.isLt; omega⟩

theorem middle_child_slot_range {b a : Nat} (hArity : b = 4 * a) (j : Fin (2 * a)) :
    a ≤ (middleChildSlot hArity j).val ∧ (middleChildSlot hArity j).val < 3 * a := by
  change a ≤ a + j.val ∧ a + j.val < 3 * a
  have h := j.isLt
  omega

theorem middle_child_lengths_half_at_depth (b H n₀ a : Nat) (d : Fin H) (hArity : b = 4 * a) :
    sumFin (fun _v : Fin (b ^ d.val) => sumFin (fun _j : Fin (2 * a) => childWidth b H n₀ d)) =
      (b ^ H * n₀) / 2 := by
  let w := childWidth b H n₀ d
  have hTwice : (b ^ d.val * (2 * a * w)) * 2 = b ^ H * n₀ := by
    calc
      _ = b ^ d.val * ((4 * a) * w) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      _ = _ := by rw [← hArity]; exact exact_level_query_width b H n₀ d
  change sumFin (fun _v : Fin (b ^ d.val) => sumFin (fun _j : Fin (2 * a) => w)) = _
  rw [sumFin_const (2 * a) w, sumFin_const, ← hTwice, Nat.mul_div_cancel _ (by decide : 0 < 2)]

end TwoTapes.ReplyCutResource
