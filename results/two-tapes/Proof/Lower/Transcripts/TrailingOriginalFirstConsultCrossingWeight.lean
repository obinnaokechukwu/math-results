module

public import TrailingInputConsultLocation
public import MiddleAccurateResourceWeight

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

/-- The literal original half-open child reply-ordinal interval. -/
def originalChronologicalChildContains {b H : Nat} (leaf base ordinal : Nat)
    (v : Parent b H) (j : Fin b) : Prop :=
  let width := childWidth b H leaf v.1
  let left := parentStart b H leaf base v + j.val * width
  left ≤ ordinal ∧ ordinal < left + width

/-- The authentic original classifier's exact crossing branch, on the
literal child reply interval. It uses the existing observed first query
consultation, not a second detector. -/
def trailingOriginalFirstConsultCrosses {p b H : Nat} {Cmd Reply : Type}
    (rows : List (TrailingReport p Cmd Reply)) (leaf base span : Nat)
    (v : Parent b H) (j : Fin b) : Prop :=
  let width := childWidth b H leaf v.1
  let lo := parentStart b H leaf base v + j.val * width
  trailingChildConsultCase base span lo (lo + width) rows = .crossesFirst

/-- The genuine classifier crosses exactly when its genuine first
query-consultation report is in the original half-open child interval. -/
theorem trailing_original_crosses_first_iff_first_report_in_child
    {p b H : Nat} {Cmd Reply : Type} (rows : List (TrailingReport p Cmd Reply))
    (leaf base span : Nat) (v : Parent b H) (j : Fin b) :
    trailingOriginalFirstConsultCrosses rows leaf base span v j ↔
      ∃ report, firstObservedQueryConsultation base span rows = some report ∧
        originalChronologicalChildContains leaf base report.ordinalBefore v j := by
  by_cases missing : firstObservedQueryConsultation base span rows = none
  · constructor
    · intro impossible
      simp [trailingOriginalFirstConsultCrosses, trailingChildConsultCase, missing] at impossible
    · rintro ⟨report, seen, _⟩
      simp [missing] at seen
  · obtain ⟨report, first⟩ := Option.ne_none_iff_exists'.mp missing
    let width := childWidth b H leaf v.1
    let lo := parentStart b H leaf base v + j.val * width
    have literal :
        trailingChildConsultCase base span lo (lo + width) rows = .crossesFirst ↔
          lo ≤ report.ordinalBefore ∧ report.ordinalBefore < lo + width := by
      by_cases already : report.ordinalBefore < lo
      · have notIn : ¬ lo ≤ report.ordinalBefore := Nat.not_le_of_gt already
        simp [trailingChildConsultCase, first, already, notIn]
      · by_cases inEnd : report.ordinalBefore < lo + width
        · have atLo : lo ≤ report.ordinalBefore := Nat.le_of_not_gt already
          simp [trailingChildConsultCase, first, already, inEnd, atLo]
        · simp [trailingChildConsultCase, first, already, inEnd]
    constructor
    · intro crossing
      exact ⟨report, first, literal.mp crossing⟩
    · rintro ⟨other, seen, inside⟩
      have same : report = other := Option.some.inj (first.symm.trans seen)
      subst other
      exact literal.mpr inside

/-- A fixed ordinal belongs to at most one original child slot at each
depth, including the boundary cases at exact child entries. -/
theorem original_chronological_child_slot_unique_at_depth
    {b H : Nat} (leaf base ordinal : Nat) (d : Fin H)
    (i k : Fin (b ^ d.val)) (j l : Fin b)
    (inI : originalChronologicalChildContains leaf base ordinal ⟨d, i⟩ j)
    (inK : originalChronologicalChildContains leaf base ordinal ⟨d, k⟩ l) :
    i = k ∧ j = l := by
  let width := childWidth b H leaf d
  have slot (a : Fin (b ^ d.val)) (c : Fin b)
      (inside : originalChronologicalChildContains leaf base ordinal ⟨d, a⟩ c) :
      (ordinal - base) / width = a.val * b + c.val := by
    let left := base + a.val * (b * width) + c.val * width
    have normalize : left = base + (a.val * b + c.val) * width := by
      change base + a.val * (b * width) + c.val * width = _
      rw [Nat.add_mul, Nat.mul_assoc a.val b width, Nat.add_assoc]
    change left ≤ ordinal ∧ ordinal < left + width at inside
    rw [normalize] at inside
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega
  have code := (slot i j inI).symm.trans (slot k l inK)
  have quotient (a : Fin (b ^ d.val)) (c : Fin b) :
      (a.val * b + c.val) / b = a.val := by
    apply Nat.div_eq_of_lt_le
    · exact Nat.le_add_right _ _
    · rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left c.isLt _
  have sameParent : i = k :=
    Fin.ext ((quotient i j).symm.trans ((congrArg (fun x : Nat => x / b) code).trans (quotient k l)))
  subst k
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel code)⟩

private theorem original_sumFin_only_one_le {n : Nat} (f : Fin n → Nat) (i : Fin n)
    (bound : Nat) (atI : f i ≤ bound) (zero : ∀ j, j ≠ i → f j = 0) : sumFin f ≤ bound := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [sumFin_succ]
    cases i using Fin.cases with
    | zero =>
      have tail : sumFin (fun j : Fin n => f j.succ) ≤ sumFin (fun _ : Fin n => 0) :=
        sumFin_le _ _ (fun j => Nat.le_of_eq (zero j.succ (Fin.succ_ne_zero j)))
      rw [sumFin_const, Nat.mul_zero] at tail
      omega
    | succ i =>
      have head : f 0 = 0 := zero 0 (fun same => Fin.succ_ne_zero i same.symm)
      rw [head, Nat.zero_add]
      exact ih (fun j => f j.succ) i atI (fun j different => zero j.succ
        (fun same => different (Fin.succ_inj.mp same)))

/-- The true first recorded consultation can remove at most one original
middle child per depth. The total removed width is at most the paper's
`N*H/b`, without any independence or law for the run. -/
theorem trailing_original_first_consult_crossing_weight_le
    {p b H a : Nat} {Cmd Reply : Type} (rows : List (TrailingReport p Cmd Reply))
    (leaf N : Nat) (arity : b = 4 * a) (branch : 0 < b)
    (queryWidth : b ^ H * leaf = N) :
    middleTrueWeight (H := H) arity leaf
      (trailingOriginalFirstConsultCrosses (H := H) rows leaf N N) ≤ N * H / b := by
  classical
  let hit (v : Parent b H) (j : Fin b) := trailingOriginalFirstConsultCrosses rows leaf N N v j
  let score (v : Parent b H) (j : Fin b) := if hit v j then childWidth b H leaf v.1 else 0
  have unique (d : Fin H) (i k : Fin (b ^ d.val)) (j l : Fin b)
      (hi : hit ⟨d, i⟩ j) (hk : hit ⟨d, k⟩ l) : i = k ∧ j = l := by
    obtain ⟨x, firstX, inI⟩ :=
      (trailing_original_crosses_first_iff_first_report_in_child rows leaf N N ⟨d, i⟩ j).mp hi
    obtain ⟨y, firstY, inK⟩ :=
      (trailing_original_crosses_first_iff_first_report_in_child rows leaf N N ⟨d, k⟩ l).mp hk
    have xy : x = y := Option.some.inj (firstX.symm.trans firstY)
    subst y
    exact original_chronological_child_slot_unique_at_depth leaf N x.ordinalBefore d i k j l inI inK
  have noAtParent (d : Fin H) (i : Fin (b ^ d.val)) (none : ∀ j, ¬ hit ⟨d, i⟩ j) :
      sumFin (score ⟨d, i⟩) = 0 := by
    have zs : score ⟨d, i⟩ = fun _ : Fin b => 0 := by
      funext j
      exact ite_eq_right (none j)
    rw [zs, sumFin_const, Nat.mul_zero]
  have depthBound (d : Fin H) :
      sumFin (fun i : Fin (b ^ d.val) => sumFin (score ⟨d, i⟩)) ≤ childWidth b H leaf d := by
    by_cases any : ∃ i : Fin (b ^ d.val), ∃ j : Fin b, hit ⟨d, i⟩ j
    · obtain ⟨i, j, actual⟩ := any
      apply original_sumFin_only_one_le _ i
      · apply original_sumFin_only_one_le _ j
        · change (if hit ⟨d, i⟩ j then childWidth b H leaf d else 0) ≤ _
          rw [ite_eq_left actual]
          exact Nat.le_refl _
        · intro l different
          have none : ¬ hit ⟨d, i⟩ l := fun both => different (unique d i i l j both actual).2
          exact ite_eq_right none
      · intro k different
        exact noAtParent d k (fun l both => different (unique d k i l j both actual).1)
    · have allZero : (fun i : Fin (b ^ d.val) => sumFin (score ⟨d, i⟩)) =
          fun _ : Fin (b ^ d.val) => 0 := by
        funext i
        exact noAtParent d i (fun j got => any ⟨i, j, got⟩)
      rw [allZero, sumFin_const, Nat.mul_zero]
      exact Nat.zero_le _
  have widthBound (d : Fin H) : childWidth b H leaf d ≤ N / b := by
    apply (Nat.le_div_iff_mul_le branch).mpr
    have scale := exact_level_query_width b H leaf d
    rw [queryWidth] at scale
    rw [Nat.mul_comm (childWidth b H leaf d) b, ← scale]
    simpa only [Nat.one_mul] using
      (Nat.mul_le_mul_right (b * childWidth b H leaf d)
        (Nat.succ_le_of_lt (Nat.pow_pos branch : 0 < b ^ d.val)))
  change middleChildSum arity score ≤ N * H / b
  calc
    _ ≤ allChildSum score := middle_child_sum_le_all arity score
    _ ≤ sumFin (fun _ : Fin H => N / b) := by
      unfold allChildSum
      exact sumFin_le _ _ (fun d => Nat.le_trans (depthBound d) (widthBound d))
    _ = H * (N / b) := sumFin_const H (N / b)
    _ ≤ N * H / b := by
      apply (Nat.le_div_iff_mul_le branch).mpr
      rw [Nat.mul_assoc, Nat.mul_comm N H]
      exact Nat.mul_le_mul_left H (Nat.div_mul_le_self N b)

end TwoTapes.TrailingInput
