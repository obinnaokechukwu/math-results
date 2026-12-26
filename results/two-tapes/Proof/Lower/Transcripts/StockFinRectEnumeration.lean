module

public import IndexedMiddleExpectedDebit

@[expose] public section

/-! Exact rectangular uniform enumeration using only stock Fin and lists. -/

namespace TwoTapes.ReplyCutResource

def rectDecode {n m : Nat} (k : Fin (n * m)) : Fin n × Fin m := by
  have hm : 0 < m := by
    cases m with
    | zero =>
      have h : k.val < 0 := by simpa only [Nat.mul_zero] using k.isLt
      exact False.elim (Nat.not_lt_zero _ h)
    | succ m => exact Nat.zero_lt_succ _
  exact (⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩, ⟨k.val % m, Nat.mod_lt _ hm⟩)

def rectEncode {n m : Nat} (i : Fin n) (j : Fin m) : Fin (n * m) :=
  ⟨i.val * m + j.val, by
    calc
      _ < i.val * m + m := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)⟩

theorem rect_decode_encode {n m : Nat} (i : Fin n) (j : Fin m) :
    rectDecode (rectEncode i j) = (i, j) := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  refine Prod.ext ?_ ?_
  · apply Fin.ext
    change (i.val * m + j.val) / m = i.val
    rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · apply Fin.ext
    exact Nat.mul_add_mod_of_lt j.isLt

theorem rect_encode_decode {n m : Nat} (k : Fin (n * m)) :
    rectEncode (rectDecode k).1 (rectDecode k).2 = k := by
  apply Fin.ext
  exact Nat.div_add_mod' k.val m

private theorem sumFin_cast_length {n m : Nat} (h : n = m) (f : Fin n → Nat) :
    sumFin f = sumFin (fun j : Fin m => f (Fin.cast h.symm j)) := by
  subst m
  rfl

private theorem sumFin_add_parts {n m : Nat} (f : Fin (n + m) → Nat) :
    sumFin f = sumFin (fun i : Fin n => f (Fin.castAdd m i)) +
      sumFin (fun j : Fin m => f (Fin.natAdd n j)) := by
  unfold sumFin
  rw [List.ofFn_add, List.sum_append_nat]
  have hMap : (fun i : Fin n => f (Fin.castLE (Nat.le_add_right n m) i)) =
      fun i : Fin n => f (Fin.castAdd m i) := by
    funext i
    exact congrArg f (Fin.ext rfl)
  rw [hMap]

/-- Enumeration by one Fin(n*m) and nested Fin n / Fin m give identical
uniform sums, in genuine row-major order. No external product typeclass
or finite BigOperators module is needed. -/
theorem sumFin_over_rectangular_indices {n m : Nat} (f : Fin n → Fin m → Nat) :
    sumFin (fun k : Fin (n * m) => f (rectDecode k).1 (rectDecode k).2) =
      sumFin (fun i : Fin n => sumFin (f i)) := by
  induction n with
  | zero =>
    calc
      _ = sumFin (fun j : Fin 0 =>
          f (rectDecode (Fin.cast (Nat.zero_mul m).symm j)).1
            (rectDecode (Fin.cast (Nat.zero_mul m).symm j)).2) :=
        sumFin_cast_length (Nat.zero_mul m) (fun k : Fin (0 * m) => f (rectDecode k).1 (rectDecode k).2)
      _ = _ := by simp only [sumFin, List.ofFn_zero, List.sum_nil]
  | succ n ih =>
    let h : (n + 1) * m = n * m + m := Nat.succ_mul n m
    let E (k : Fin (n * m + m)) := rectDecode (Fin.cast h.symm k)
    have hLeft (k : Fin (n * m)) :
        E (Fin.castAdd m k) = ((rectDecode k).1.castSucc, (rectDecode k).2) := by
      refine Prod.ext ?_ ?_ <;> exact Fin.ext rfl
    have hRight (j : Fin m) : E (Fin.natAdd (n * m) j) = (Fin.last n, j) := by
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      refine Prod.ext ?_ ?_
      · apply Fin.ext
        change (n * m + j.val) / m = n
        rw [Nat.mul_comm n m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      · apply Fin.ext
        exact Nat.mul_add_mod_of_lt j.isLt
    have hFirst :
        (fun k : Fin (n * m) => f (E (Fin.castAdd m k)).1 (E (Fin.castAdd m k)).2) =
        fun k => f (rectDecode k).1.castSucc (rectDecode k).2 := by
      funext k
      rw [hLeft]
    have hLast :
        (fun j : Fin m => f (E (Fin.natAdd (n * m) j)).1 (E (Fin.natAdd (n * m) j)).2) =
        f (Fin.last n) := by
      funext j
      rw [hRight]
    calc
      _ = sumFin (fun k : Fin (n * m + m) => f (E k).1 (E k).2) := sumFin_cast_length h _
      _ = sumFin (fun k : Fin (n * m) => f (E (Fin.castAdd m k)).1 (E (Fin.castAdd m k)).2) +
          sumFin (fun j : Fin m => f (E (Fin.natAdd (n * m) j)).1 (E (Fin.natAdd (n * m) j)).2) :=
        sumFin_add_parts _
      _ = sumFin (fun i : Fin n => sumFin (f i.castSucc)) + sumFin (f (Fin.last n)) := by
        rw [hFirst, hLast, ih (fun i : Fin n => f i.castSucc)]
      _ = _ := (sumFin_last (fun i : Fin (n + 1) => sumFin (f i))).symm

theorem index_count_over_rectangular_indices {n m : Nat} (P : Fin n → Fin m → Prop) :
    indexEventCount (fun k : Fin (n * m) => P (rectDecode k).1 (rectDecode k).2) =
      sumFin (fun i => indexEventCount (P i)) := by
  exact sumFin_over_rectangular_indices
    (fun i j => @ite Nat (P i j) (Classical.propDecidable (P i j)) 1 0)

theorem sumFin_lt_on_nonempty {n : Nat} (hn : 0 < n) (f g : Fin n → Nat)
    (h : ∀ i, f i < g i) : sumFin f < sumFin g := by
  cases n with
  | zero => omega
  | succ n =>
    rw [sumFin_succ f, sumFin_succ g]
    exact Nat.add_lt_add_of_lt_of_le (h 0)
      (sumFin_le _ _ (fun j : Fin n => Nat.le_of_lt (h j.succ)))

end TwoTapes.ReplyCutResource
