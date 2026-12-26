module

public import ReplyCutResourceCore

@[expose] public section

/-! Pointwise weight G and its exact slow-time/overlap resource debit. -/

namespace TwoTapes.ReplyCutResource

def intervalSlot {start len full : Nat} (h : start + len ≤ full) (i : Fin len) : Fin full :=
  ⟨start + i.val, by have hi := i.isLt; omega⟩

/-- Summing true middle addresses never costs more than summing every
original child address, with each original address counted once. -/
theorem sumFin_interval_le {full : Nat} (start len : Nat) (h : start + len ≤ full)
    (f : Fin full → Nat) :
    sumFin (fun i : Fin len => f (intervalSlot h i)) ≤ sumFin f := by
  induction full generalizing start len with
  | zero =>
    have hLen : len = 0 := by omega
    subst len
    exact Nat.zero_le _
  | succ full ih =>
    let trimmed := fun j : Fin full => f j.castSucc
    have hFull : sumFin f = sumFin trimmed + f (Fin.last full) := sumFin_last f
    by_cases hIn : start + len ≤ full
    · have hMap : (fun i : Fin len => f (intervalSlot h i)) =
            (fun i : Fin len => trimmed (intervalSlot hIn i)) := by
          funext i
          exact congrArg f (Fin.ext rfl)
      rw [hMap, hFull]
      exact Nat.le_trans (ih start len hIn trimmed) (Nat.le_add_right _ _)
    · have hEnd : start + len = full + 1 := by omega
      cases len with
      | zero => exact Nat.zero_le _
      | succ len =>
        have hLower : start + len ≤ full := by omega
        have hMap : (fun i : Fin len => f (intervalSlot h i.castSucc)) =
              (fun i : Fin len => trimmed (intervalSlot hLower i)) := by
            funext i
            exact congrArg f (Fin.ext rfl)
        have hLast : intervalSlot h (Fin.last len) = Fin.last full := by
          apply Fin.ext
          change start + len = full
          omega
        rw [sumFin_last (fun i : Fin (len + 1) => f (intervalSlot h i)), hMap, hLast, hFull]
        exact Nat.add_le_add_right (ih start len hLower trimmed) _

def allChildSum {b H : Nat} (f : Parent b H → Fin b → Nat) : Nat :=
  sumFin (fun d : Fin H => sumFin (fun a : Fin (b ^ d.val) => sumFin (f ⟨d, a⟩)))

def middleChildSum {b H a : Nat} (hArity : b = 4 * a) (f : Parent b H → Fin b → Nat) : Nat :=
  sumFin (fun d : Fin H => sumFin (fun v : Fin (b ^ d.val) => sumFin
    (fun j : Fin (2 * a) => f ⟨d, v⟩ (middleChildSlot hArity j))))

theorem middle_child_sum_le_all {b H a : Nat} (hArity : b = 4 * a)
    (f : Parent b H → Fin b → Nat) : middleChildSum hArity f ≤ allChildSum f := by
  have h : a + 2 * a ≤ b := by omega
  unfold middleChildSum allChildSum
  apply sumFin_le
  intro d
  apply sumFin_le
  intro v
  exact sumFin_interval_le a (2 * a) h (f ⟨d, v⟩)

theorem middle_child_sum_mono {b H a : Nat} (hArity : b = 4 * a)
    (f g : Parent b H → Fin b → Nat) (h : ∀ v j, f v j ≤ g v j) :
    middleChildSum hArity f ≤ middleChildSum hArity g := by
  unfold middleChildSum
  exact sumFin_le _ _ (fun d => sumFin_le _ _ (fun v => sumFin_le _ _ (fun j => h ⟨d, v⟩ _)))

theorem middle_child_sum_add {b H a : Nat} (hArity : b = 4 * a)
    (f g : Parent b H → Fin b → Nat) :
    middleChildSum hArity (fun v j => f v j + g v j) =
      middleChildSum hArity f + middleChildSum hArity g := by
  simp only [middleChildSum, sumFin_add]

noncomputable def middleTrueWeight {b H a : Nat} (hArity : b = 4 * a)
    (n₀ : Nat) (hit : Parent b H → Fin b → Prop) : Nat := by
  classical
  exact middleChildSum hArity (fun v j => if hit v j then childWidth b H n₀ v.1 else 0)

def threeCheap {T t b H : Nat} (r : ReplyCuts T t) (n₀ q D overlapDen : Nat)
    (ρ : Parent b H → Fin b → Nat) (v : Parent b H) (j : Fin b) : Prop :=
  resourceParentTicks r n₀ q v ≤ D * (b * childWidth b H n₀ v.1) ∧
  resourceChildTicks r n₀ q v j ≤ D * childWidth b H n₀ v.1 ∧
  overlapDen * ρ v j ≤ childWidth b H n₀ v.1

/-- All designated middle children have exactly H*N/2 total stage weight. -/
theorem middle_true_weight_all {b H a : Nat} (hArity : b = 4 * a) (n₀ : Nat) :
    middleTrueWeight (H := H) hArity n₀ (fun _ _ => True) = H * ((b ^ H * n₀) / 2) := by
  classical
  simp only [middleTrueWeight, middleChildSum, ite_true]
  have h : (fun d : Fin H => sumFin (fun _v : Fin (b ^ d.val) =>
    sumFin (fun _j : Fin (2 * a) => childWidth b H n₀ d))) =
      (fun _d : Fin H => (b ^ H * n₀) / 2) := by
    funext d
    exact middle_child_lengths_half_at_depth b H n₀ a d hArity
  rw [h, sumFin_const]

/-- Pointwise version of the upper estimate for G in §7. Whole-parent
time and child time are charged per depth, excess overlap globally.
Only the residual accurate-and-cheap middle children remain. -/
theorem middle_accuracy_resource_ledger {T t b H a : Nat}
    (r : ReplyCuts T t) (hArity : b = 4 * a) (n₀ q D overlapDen : Nat)
    (ρ : Parent b H → Fin b → Nat) (p : Nat) (hOnce : totalOverlap ρ ≤ p * t)
    (hD : 0 < D) (hDepth : H ≤ D) (hQuery : q + b ^ H * n₀ ≤ T)
    (accurate : Parent b H → Fin b → Prop) :
    middleTrueWeight hArity n₀ accurate ≤ (2 + overlapDen * p) * t +
      middleTrueWeight hArity n₀ (fun v j => accurate v j ∧ threeCheap r n₀ q D overlapDen ρ v j) := by
  classical
  let m (v : Parent b H) := childWidth b H n₀ v.1
  let par (v : Parent b H) (_j : Fin b) :=
    if D * (b * m v) < resourceParentTicks r n₀ q v then m v else 0
  let one (v : Parent b H) (j : Fin b) :=
    if D * m v < resourceChildTicks r n₀ q v j then m v else 0
  let ov (v : Parent b H) (j : Fin b) := if m v < overlapDen * ρ v j then m v else 0
  let rest (v : Parent b H) (j : Fin b) :=
    if accurate v j ∧ threeCheap r n₀ q D overlapDen ρ v j then m v else 0
  let acc (v : Parent b H) (j : Fin b) := if accurate v j then m v else 0
  have hEach (v : Parent b H) (j : Fin b) : acc v j ≤ par v j + one v j + ov v j + rest v j := by
    by_cases ha : accurate v j
    · by_cases hp : D * (b * m v) < resourceParentTicks r n₀ q v
      · simp only [acc, par, ite_eq_left ha, ite_eq_left hp]; omega
      · by_cases ht : D * m v < resourceChildTicks r n₀ q v j
        · simp only [acc, one, ite_eq_left ha, ite_eq_left ht]; omega
        · by_cases ho : m v < overlapDen * ρ v j
          · simp only [acc, ov, ite_eq_left ha, ite_eq_left ho]; omega
          · have good : threeCheap r n₀ q D overlapDen ρ v j :=
              ⟨Nat.le_of_not_gt hp, Nat.le_of_not_gt ht, Nat.le_of_not_gt ho⟩
            have h := And.intro ha good
            simp only [acc, par, one, ov, rest, ite_eq_left ha, ite_eq_right hp, ite_eq_right ht, ite_eq_right ho,
              ite_eq_left h, Nat.zero_add, Nat.le_refl]
    · simp only [acc, ite_eq_right ha, Nat.zero_le]
  have hP :
      allChildSum par = sumFin (fun d : Fin H => slowParentSlotsAt r b H n₀ q D d) := by
    unfold allChildSum
    apply congrArg (fun f : Fin H → Nat => sumFin f)
    funext d
    change sumFin (fun v : Fin (b ^ d.val) => sumFin (par ⟨d, v⟩)) =
      slowParentSlotsAt r b H n₀ q D d
    unfold slowParentSlotsAt
    apply congrArg (fun f : Fin (b ^ d.val) → Nat => sumFin f)
    funext v
    change sumFin (fun _j : Fin b => if D * (b * childWidth b H n₀ d) <
      resourceParentTicks r n₀ q (⟨d, v⟩ : Parent b H) then childWidth b H n₀ d else 0) =
      (if D * (b * childWidth b H n₀ d) < resourceParentTicks r n₀ q (⟨d, v⟩ : Parent b H)
        then b * childWidth b H n₀ d else 0)
    rw [sumFin_const]
    by_cases h : D * (b * childWidth b H n₀ d) < resourceParentTicks r n₀ q (⟨d, v⟩ : Parent b H)
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, Nat.mul_zero]
  have hOne :
      allChildSum one = sumFin (fun d : Fin H => slowChildSlotsAt r b H n₀ q D d) := by rfl
  have hOv : allChildSum ov = excessiveOverlapSlots ρ n₀ 1 overlapDen := by
    simp only [ov, allChildSum, excessiveOverlapSlots, Nat.one_mul, m]
  have hTime := resource_slow_slots_all_depths r b H n₀ q D hD hDepth hQuery
  have hOverlap : excessiveOverlapSlots ρ n₀ 1 overlapDen ≤ overlapDen * (p * t) := by
    simpa only [Nat.one_mul] using excessive_overlap_slots_charge ρ p t n₀ 1 overlapDen hOnce
  have hDebit : allChildSum par + allChildSum one + allChildSum ov ≤ (2 + overlapDen * p) * t := by
    rw [hP, hOne, hOv]
    calc
      _ ≤ 2 * t + overlapDen * (p * t) := Nat.add_le_add hTime hOverlap
      _ = _ := by rw [Nat.add_mul, Nat.mul_assoc overlapDen p t]
  have hAccWeight : middleTrueWeight hArity n₀ accurate = middleChildSum hArity acc := by
    unfold middleTrueWeight
    apply congrArg (middleChildSum hArity)
    funext v j
    by_cases h : accurate v j
    · simp only [acc, m, ite_eq_left h]
    · simp only [acc, ite_eq_right h]
  have hRestWeight : middleTrueWeight hArity n₀
      (fun v j => accurate v j ∧ threeCheap r n₀ q D overlapDen ρ v j) =
      middleChildSum hArity rest := by
    unfold middleTrueWeight
    apply congrArg (middleChildSum hArity)
    funext v j
    by_cases h : accurate v j ∧ threeCheap r n₀ q D overlapDen ρ v j
    · simp only [rest, m, ite_eq_left h]
    · simp only [rest, ite_eq_right h]
  rw [hAccWeight, hRestWeight]
  calc
    _ ≤ middleChildSum hArity (fun v j => par v j + one v j + ov v j + rest v j) :=
      middle_child_sum_mono hArity _ _ hEach
    _ = middleChildSum hArity par + middleChildSum hArity one + middleChildSum hArity ov +
        middleChildSum hArity rest := by simp only [middle_child_sum_add]
    _ ≤ allChildSum par + allChildSum one + allChildSum ov + middleChildSum hArity rest :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (middle_child_sum_le_all hArity par)
        (middle_child_sum_le_all hArity one)) (middle_child_sum_le_all hArity ov)) _
    _ ≤ _ := Nat.add_le_add_right hDebit _

end TwoTapes.ReplyCutResource
