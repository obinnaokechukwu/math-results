module

public import MiddleAccurateResourceWeight

@[expose] public section

/-! Pure Init uniform-index weighted expectation; no Mathlib sum or Fintype imports. -/

namespace TwoTapes.ReplyCutResource

/-- Uniform indexed form of the exact weighted count. Rewriting a
Fintype population into these indices is a separate tiny adapter. -/
theorem indexed_middle_weight_by_count {samples b H a : Nat}
    (hArity : b = 4 * a) (n₀ : Nat) (event : Fin samples → Parent b H → Fin b → Prop) :
    sumFin (fun x => middleTrueWeight hArity n₀ (event x)) =
      middleChildSum hArity (fun v j => childWidth b H n₀ v.1 * indexEventCount (fun x => event x v j)) := by
  simp only [middleTrueWeight, middleChildSum]
  rw [sumFin_comm]
  apply congrArg (fun f : Fin H → Nat => sumFin f)
  funext d
  rw [sumFin_comm]
  apply congrArg (fun f : Fin (b ^ d.val) → Nat => sumFin f)
  funext v
  rw [sumFin_comm]
  apply congrArg (fun f : Fin (2 * a) → Nat => sumFin f)
  funext j
  exact indexed_indicator_weight (fun x => event x ⟨d, v⟩ (middleChildSlot hArity j))
    (childWidth b H n₀ d)

private theorem middle_sum_mul_left {b H a : Nat} (hArity : b = 4 * a) (c : Nat)
    (f : Parent b H → Fin b → Nat) :
    c * middleChildSum hArity f = middleChildSum hArity (fun v j => c * f v j) := by
  simp only [middleChildSum, mul_sumFin]

private theorem middle_sum_mono_designated {b H a : Nat} (hArity : b = 4 * a)
    (f g : Parent b H → Fin b → Nat)
    (h : ∀ v (j : Fin (2 * a)), f v (middleChildSlot hArity j) ≤ g v (middleChildSlot hArity j)) :
    middleChildSum hArity f ≤ middleChildSum hArity g := by
  unfold middleChildSum
  exact sumFin_le _ _ (fun d => sumFin_le _ _ (fun v => sumFin_le _ _ (fun j => h ⟨d, v⟩ j)))

/-- Exact original-population finite weighted G debit in Nat. The
actual pointwise time/overlap cost is the audited stock-list ledger.
No Fintype, Finset, heavy math import or arbitrary-real probability
theorem is needed for this comparison. -/
theorem indexed_middle_distributional_time_lower {samples T b H a : Nat}
    (hArity : b = 4 * a) (n₀ q D p overlapDen g : Nat)
    (time : Fin samples → Nat) (cuts : ∀ x, ReplyCuts T (time x))
    (ρ : Fin samples → Parent b H → Fin b → Nat)
    (hOnce : ∀ x, totalOverlap (ρ x) ≤ p * time x)
    (hD : 0 < D) (hDepth : H ≤ D) (hQuery : q + b ^ H * n₀ ≤ T)
    (accurate : Fin samples → Parent b H → Fin b → Prop)
    (hAccuracy : ∀ v (j : Fin (2 * a)), samples ≤
      g * indexEventCount (fun x => accurate x v (middleChildSlot hArity j)))
    (hRare : ∀ v (j : Fin (2 * a)), (2 * g) * indexEventCount (fun x =>
      accurate x v (middleChildSlot hArity j) ∧
        threeCheap (cuts x) n₀ q D overlapDen (ρ x) v (middleChildSlot hArity j)) ≤ samples) :
    (H * ((b ^ H * n₀) / 2)) * samples ≤ (2 * g * (2 + overlapDen * p)) * sumFin time := by
  classical
  let pop := samples
  let W := H * ((b ^ H * n₀) / 2)
  let m (v : Parent b H) := childWidth b H n₀ v.1
  let K := 2 + overlapDen * p
  let hit x v j := accurate x v j ∧ threeCheap (cuts x) n₀ q D overlapDen (ρ x) v j
  let accWeight x := middleTrueWeight hArity n₀ (accurate x)
  let hitWeight x := middleTrueWeight hArity n₀ (hit x)
  let accTotal := sumFin accWeight
  let hitTotal := sumFin hitWeight
  let timeTotal := sumFin time
  have hCover : middleChildSum hArity (fun v _ => m v) = W := by
    simpa only [middleTrueWeight, ite_true] using (middle_true_weight_all (H := H) hArity n₀)
  have hPopWeight : middleChildSum hArity (fun v _ => m v * pop) = W * pop := by
    calc
      _ = middleChildSum hArity (fun v _ => pop * m v) := by
        apply congrArg (middleChildSum hArity)
        funext v j
        exact Nat.mul_comm _ _
      _ = pop * middleChildSum hArity (fun v _ => m v) :=
        (middle_sum_mul_left hArity pop _).symm
      _ = _ := by rw [hCover, Nat.mul_comm pop W]
  have hAcc : W * pop ≤ g * accTotal := by
    change W * pop ≤ g * sumFin (fun x => middleTrueWeight hArity n₀ (accurate x))
    rw [indexed_middle_weight_by_count hArity n₀ accurate]
    calc
      _ = middleChildSum hArity (fun v _ => m v * pop) := hPopWeight.symm
      _ ≤ middleChildSum hArity (fun v j => g * (m v * indexEventCount (fun x => accurate x v j))) := by
        apply middle_sum_mono_designated
        intro v j
        calc
          _ ≤ m v * (g * indexEventCount (fun x => accurate x v (middleChildSlot hArity j))) :=
            Nat.mul_le_mul_left _ (hAccuracy v j)
          _ = _ := by ac_rfl
      _ = _ := (middle_sum_mul_left hArity g _).symm
  have hHit : (2 * g) * hitTotal ≤ W * pop := by
    change (2 * g) * sumFin (fun x => middleTrueWeight hArity n₀ (hit x)) ≤ W * pop
    rw [indexed_middle_weight_by_count hArity n₀ hit]
    calc
      _ = middleChildSum hArity (fun v j => (2 * g) * (m v * indexEventCount (fun x => hit x v j))) :=
        middle_sum_mul_left hArity (2 * g) _
      _ ≤ middleChildSum hArity (fun v _ => m v * pop) := by
        apply middle_sum_mono_designated
        intro v j
        calc
          _ = m v * ((2 * g) * indexEventCount (fun x => hit x v (middleChildSlot hArity j))) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_left _ (hRare v j)
      _ = _ := hPopWeight
  have hLedger : accTotal ≤ K * timeTotal + hitTotal := by
    calc
      _ ≤ sumFin (fun x : Fin samples => K * time x + hitWeight x) := sumFin_le _ _ fun x =>
        middle_accuracy_resource_ledger (cuts x) hArity n₀ q D overlapDen (ρ x) p
          (hOnce x) hD hDepth hQuery (accurate x)
      _ = _ := by rw [sumFin_add, ← mul_sumFin] <;> rfl
  have hTwice : (W * pop) + (W * pop) ≤ (2 * g * K) * timeTotal + (W * pop) := by
    calc
      _ = 2 * (W * pop) := (Nat.two_mul _).symm
      _ ≤ 2 * (g * accTotal) := Nat.mul_le_mul_left _ hAcc
      _ ≤ 2 * (g * (K * timeTotal + hitTotal)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ hLedger)
      _ = (2 * g * K) * timeTotal + (2 * g) * hitTotal := by
        rw [← Nat.mul_assoc 2 g (K * timeTotal + hitTotal), Nat.mul_add, Nat.mul_assoc (2 * g) K timeTotal]
      _ ≤ _ := Nat.add_le_add_left hHit _
  change W * pop ≤ (2 * g * K) * timeTotal
  omega

end TwoTapes.ReplyCutResource
