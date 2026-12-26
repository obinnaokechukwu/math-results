module

public import MiddleAccurateResourceWeight
public import TrailingOriginalSelectedRowArithmetic

@[expose] public section

namespace TwoTapes.ReplyCutResource

private theorem crossing_indexed_middle_weight_by_count {samples b H a : Nat}
    (arity : b = 4 * a) (leaf : Nat) (event : Fin samples → Parent b H → Fin b → Prop) :
    sumFin (fun x => middleTrueWeight arity leaf (event x)) =
      middleChildSum arity
        (fun v j => childWidth b H leaf v.1 * indexEventCount (fun x => event x v j)) := by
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
  exact indexed_indicator_weight (fun x => event x ⟨d, v⟩ (middleChildSlot arity j))
    (childWidth b H leaf d)

private theorem crossing_middle_sum_mul_left {b H a : Nat} (arity : b = 4 * a) (c : Nat)
    (f : Parent b H → Fin b → Nat) :
    c * middleChildSum arity f = middleChildSum arity (fun v j => c * f v j) := by
  simp only [middleChildSum, mul_sumFin]

private theorem crossing_middle_sum_mono {b H a : Nat} (arity : b = 4 * a)
    (f g : Parent b H → Fin b → Nat)
    (h : ∀ v (j : Fin (2 * a)), f v (middleChildSlot arity j) ≤ g v (middleChildSlot arity j)) :
    middleChildSum arity f ≤ middleChildSum arity g := by
  unfold middleChildSum
  exact sumFin_le _ _ (fun d => sumFin_le _ _
    (fun v => sumFin_le _ _ (fun j => h ⟨d, v⟩ j)))

private theorem crossing_population_middle_weight {b H a : Nat} (arity : b = 4 * a)
    (leaf pop : Nat) :
    middleChildSum (H := H) arity (fun v _ => childWidth b H leaf v.1 * pop) =
      (H * ((b ^ H * leaf) / 2)) * pop := by
  have all : middleChildSum (H := H) arity (fun v _ => childWidth b H leaf v.1) =
      H * ((b ^ H * leaf) / 2) := by
    simpa only [middleTrueWeight, ite_true] using
      (middle_true_weight_all (H := H) arity leaf)
  calc
    _ = middleChildSum (H := H) arity (fun v _ => pop * childWidth b H leaf v.1) := by
      apply congrArg (middleChildSum arity)
      funext v j
      exact Nat.mul_comm _ _
    _ = pop * middleChildSum (H := H) arity (fun v _ => childWidth b H leaf v.1) :=
      (crossing_middle_sum_mul_left arity pop _).symm
    _ = _ := by rw [all, Nat.mul_comm pop]

private theorem crossing_rows_weight {b H a samples : Nat} (arity : b = 4 * a)
    (leaf g : Nat) (event : Fin samples → Parent b H → Fin b → Prop)
    (rows : ∀ v (j : Fin (2 * a)), samples ≤
      g * indexEventCount (fun d => event d v (middleChildSlot arity j))) :
    (H * ((b ^ H * leaf) / 2)) * samples ≤
      g * sumFin (fun d => middleTrueWeight arity leaf (event d)) := by
  rw [crossing_indexed_middle_weight_by_count arity leaf event]
  calc
    _ = middleChildSum (H := H) arity (fun v _ => childWidth b H leaf v.1 * samples) :=
      (crossing_population_middle_weight arity leaf samples).symm
    _ ≤ middleChildSum arity
        (fun v j => g * (childWidth b H leaf v.1 * indexEventCount (fun d => event d v j))) := by
      apply crossing_middle_sum_mono
      intro v j
      calc
        _ ≤ childWidth b H leaf v.1 *
            (g * indexEventCount (fun d => event d v (middleChildSlot arity j))) :=
          Nat.mul_le_mul_left _ (rows v j)
        _ = _ := by ac_rfl
    _ = _ := (crossing_middle_sum_mul_left arity g _).symm

private theorem crossing_columns_weight {b H a n : Nat} (arity : b = 4 * a)
    (leaf g : Nat) (event : Fin n → Parent b H → Fin b → Prop)
    (rare : ∀ v (j : Fin (2 * a)), (2 * g) *
      indexEventCount (fun i => event i v (middleChildSlot arity j)) ≤ n) :
    (2 * g) * sumFin (fun i => middleTrueWeight arity leaf (event i)) ≤
      (H * ((b ^ H * leaf) / 2)) * n := by
  rw [crossing_indexed_middle_weight_by_count arity leaf event]
  calc
    _ = middleChildSum arity
        (fun v j => (2 * g) *
          (childWidth b H leaf v.1 * indexEventCount (fun i => event i v j))) :=
      crossing_middle_sum_mul_left arity (2 * g) _
    _ ≤ middleChildSum (H := H) arity (fun v _ => childWidth b H leaf v.1 * n) := by
      apply crossing_middle_sum_mono
      intro v j
      calc
        _ = childWidth b H leaf v.1 *
            ((2 * g) * indexEventCount (fun i => event i v (middleChildSlot arity j))) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (rare v j)
    _ = _ := crossing_population_middle_weight arity leaf n

private theorem crossing_some_index_ge_average {n : Nat}
    (nonempty : 0 < n) (f : Fin n → Nat) (bound : Nat)
    (total : n * bound ≤ sumFin f) : ∃ i : Fin n, bound ≤ f i := by
  classical
  apply Classical.byContradiction
  intro absent
  have each (i : Fin n) : f i < bound :=
    Nat.lt_of_not_ge (fun h => absent ⟨i, h⟩)
  cases n with
  | zero => omega
  | succ n =>
    have tail : sumFin (fun j : Fin n => f j.succ) ≤ n * bound := by
      rw [← sumFin_const n bound]
      exact sumFin_le _ _ (fun j => Nat.le_of_lt (each j.succ))
    have first := each 0
    rw [Nat.succ_mul, sumFin_succ] at total
    omega

/-- The exact finite crossed-product debit used by the original
physical ledger. Rows are per input, columns per table, and at most the
one allowed crossing reserve is added once per original pair. -/
theorem some_indexed_input_has_middle_mean_after_crossing
    {b H a n samples : Nat}
    (nonempty : 0 < n) (arity : b = 4 * a) (leaf g cost loss : Nat)
    (charge : Fin n → Fin samples → Nat)
    (gross hit : Fin n → Fin samples → Parent b H → Fin b → Prop)
    (reserve : (4 * g) * loss ≤ H * ((b ^ H * leaf) / 2))
    (point : ∀ i d, middleTrueWeight arity leaf (gross i d) ≤
      (cost * charge i d + loss) +
        middleTrueWeight arity leaf (fun v j => gross i d v j ∧ hit i d v j))
    (rows : ∀ v (j : Fin (2 * a)) i, samples ≤
      g * indexEventCount (fun d => gross i d v (middleChildSlot arity j)))
    (rare : ∀ v (j : Fin (2 * a)) d, (2 * g) * indexEventCount (fun i =>
      gross i d v (middleChildSlot arity j) ∧ hit i d v (middleChildSlot arity j)) ≤ n) :
    ∃ i : Fin n, (H * ((b ^ H * leaf) / 2)) * samples ≤
      (4 * g * cost) * sumFin (charge i) := by
  let W := H * ((b ^ H * leaf) / 2)
  let pairs := samples * n
  let P := W * samples * n
  let together (i : Fin n) (d : Fin samples) (v : Parent b H) (j : Fin b) :=
    gross i d v j ∧ hit i d v j
  let A (i : Fin n) (d : Fin samples) := middleTrueWeight arity leaf (gross i d)
  let R (i : Fin n) (d : Fin samples) := middleTrueWeight arity leaf (together i d)
  let atotal := sumFin (fun i => sumFin (A i))
  let rtotal := sumFin (fun i => sumFin (R i))
  let ctotal := sumFin (fun i => sumFin (charge i))
  have rowMass : P ≤ g * atotal := by
    calc
      _ = n * (W * samples) := Nat.mul_comm _ _
      _ = sumFin (fun _ : Fin n => W * samples) := (sumFin_const n _).symm
      _ ≤ sumFin (fun i : Fin n => g * sumFin (A i)) := by
        apply sumFin_le
        intro i
        exact crossing_rows_weight arity leaf g (gross i) (fun v j => rows v j i)
      _ = _ := (mul_sumFin g _).symm
  have rareMass : (2 * g) * rtotal ≤ P := by
    change (2 * g) * sumFin (fun i => sumFin (R i)) ≤ P
    rw [sumFin_comm]
    calc
      _ = sumFin (fun d : Fin samples => (2 * g) * sumFin (fun i => R i d)) :=
        mul_sumFin _ _
      _ ≤ sumFin (fun _ : Fin samples => W * n) := by
        apply sumFin_le
        intro d
        exact crossing_columns_weight arity leaf g (fun i => together i d) (fun v j => rare v j d)
      _ = _ := by rw [sumFin_const]; dsimp [P]; ac_rfl
  have pointSum (i : Fin n) :
      sumFin (A i) ≤ (cost * sumFin (charge i) + samples * loss) + sumFin (R i) := by
    calc
      _ ≤ sumFin (fun d : Fin samples => (cost * charge i d + loss) + R i d) :=
        sumFin_le _ _ (point i)
      _ = _ := by rw [sumFin_add, sumFin_add, ← mul_sumFin, sumFin_const]
  have ledger : atotal ≤ (cost * ctotal + pairs * loss) + rtotal := by
    calc
      _ ≤ sumFin (fun i : Fin n =>
          (cost * sumFin (charge i) + samples * loss) + sumFin (R i)) :=
        sumFin_le _ _ pointSum
      _ = _ := by
        rw [sumFin_add, sumFin_add, ← mul_sumFin, sumFin_const]
        dsimp [pairs, ctotal, rtotal]
        ac_rfl
  have paidLoss : (4 * g) * (pairs * loss) ≤ P := by
    calc
      _ = pairs * ((4 * g) * loss) := by ac_rfl
      _ ≤ pairs * W := Nat.mul_le_mul_left _ reserve
      _ = _ := by dsimp [pairs, P]; ac_rfl
  have twiceRare : (4 * g) * rtotal ≤ 2 * P := by
    calc
      _ = 2 * ((2 * g) * rtotal) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ rareMass
  have quart : 4 * P ≤ (4 * g * cost) * ctotal + P + 2 * P := by
    calc
      _ ≤ 4 * (g * atotal) := Nat.mul_le_mul_left _ rowMass
      _ ≤ 4 * (g * ((cost * ctotal + pairs * loss) + rtotal)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ledger)
      _ = (4 * g * cost) * ctotal + (4 * g) * (pairs * loss) + (4 * g) * rtotal := by
        simp only [Nat.mul_add] <;> ac_rfl
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left paidLoss _) twiceRare
  have pay : P ≤ (4 * g * cost) * ctotal := by omega
  have total : n * (W * samples) ≤
      sumFin (fun i => (4 * g * cost) * sumFin (charge i)) := by
    calc
      _ = P := Nat.mul_comm _ _
      _ ≤ (4 * g * cost) * ctotal := pay
      _ = _ := mul_sumFin _ _
  exact crossing_some_index_ge_average nonempty _ _ total

end TwoTapes.ReplyCutResource
