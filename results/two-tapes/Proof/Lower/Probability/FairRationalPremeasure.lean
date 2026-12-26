module

public import Init.Data.Rat.Lemmas
public import FairCountableMaskCostWitness

@[expose] public section

namespace FairPrefixMasks

/-- Exact, computable rational price of an actual finite mask. -/
def ratWeight {n : Nat} (m : Mask n) : Rat := mkRat (count m) (2^n)

theorem ratWeight_lift {n D : Nat} (h : n ≤ D) (m : Mask n) :
    ratWeight (liftTo h m) = ratWeight m := by
  unfold ratWeight
  rw [count_liftTo, Int.natCast_mul]
  have dp : (2 : Nat)^D = 2^n * 2^(D-n) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le h]
  rw [dp]
  exact Rat.mkRat_mul_right (Nat.ne_of_gt (Nat.two_pow_pos (D-n)))

theorem ratWeight_rep {n d : Nat} (m : Mask n) (p : Mask d)
    (h : ∀ x : Nat → Bool, eval m x 0 = eval p x 0) :
    ratWeight m = ratWeight p := by
  rw [← ratWeight_lift (Nat.le_max_left n d) m,
    ← ratWeight_lift (Nat.le_max_right n d) p, commonRep m p h]

private theorem mkRat_add_same (a b d : Nat) (hd : d ≠ 0) :
    mkRat a d + mkRat b d = mkRat (↑(a+b) : Int) d := by
  rw [Rat.mkRat_add_mkRat _ _ hd hd, ← Int.add_mul, ← Int.natCast_add]
  exact Rat.mkRat_mul_right hd

theorem ratWeight_cut {n : Nat} (m p : Mask n) :
    ratWeight (agree m p) + ratWeight (remove m p) = ratWeight m := by
  unfold ratWeight
  rw [mkRat_add_same _ _ (2^n) (Nat.ne_of_gt (Nat.two_pow_pos n)), count_cut]

private theorem mkRat_le_same {a b d : Nat} (hd : d ≠ 0) (h : a ≤ b) :
    mkRat a d ≤ mkRat b d := by
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, Rat.div_def, Rat.div_def]
  have denom : (0 : Rat) < (d : Rat) := Rat.natCast_lt_natCast.mpr (Nat.zero_lt_of_ne_zero hd)
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.intCast_le_intCast.mpr (Int.ofNat_le.mpr h))
    (Rat.le_of_lt (Rat.inv_pos.mpr denom))

private theorem sum_mkRat_const (xs : List Nat) (d : Nat) (hd : d ≠ 0) :
    ((xs.map (fun x : Nat => mkRat (Int.ofNat x) d)).sum) = mkRat (↑xs.sum : Int) d := by
  induction xs with
  | nil => exact (Rat.zero_mkRat d).symm
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.sum_cons, ih]
      exact mkRat_add_same _ _ _ hd

/-- Each countable mask cover has a finite initial subcover whose
normalised rational total actually pays the covered mask. -/
theorem ratWeight_le_initial_cover_cost {n : Nat} (m : Mask n)
    (depth : Nat → Nat) (p : (i : Nat) → Mask (depth i))
    (cover : ∀ x : Nat → Bool, eval m x 0 = true → ∃ i, eval (p i) x 0 = true) :
    ∃ N, (∀ x : Nat → Bool, eval m x 0 = true → ∃ i < N, eval (p i) x 0 = true) ∧
      ratWeight m ≤ (List.ofFn (fun i : Fin N => ratWeight (p i))).sum := by
  obtain ⟨N, finite, cost⟩ := countable_mask_cover_has_finite_cost_witness m depth p cover
  let D := boundedCoverDepth depth n N
  let m' := liftTo (le_boundedCoverDepth depth n N) m
  let p' := fun i : Fin N => liftTo (item_le_boundedCoverDepth depth n N i) (p i)
  let numerators := List.ofFn (fun i : Fin N => count (p' i))
  have commonCost : count m' ≤ numerators.sum := by
    simpa only [m', p', numerators, count_liftTo] using cost
  refine ⟨N, finite, ?_⟩
  calc
    ratWeight m = ratWeight m' := (ratWeight_lift (le_boundedCoverDepth depth n N) m).symm
    _ ≤ mkRat (↑numerators.sum : Int) (2^D) :=
      mkRat_le_same (Nat.ne_of_gt (Nat.two_pow_pos D)) commonCost
    _ = ((numerators.map (fun x : Nat => mkRat (Int.ofNat x) (2^D))).sum) :=
      (sum_mkRat_const _ _ (Nat.ne_of_gt (Nat.two_pow_pos D))).symm
    _ = (List.ofFn (fun i : Fin N => ratWeight (p i))).sum := by
      unfold numerators
      rw [List.map_ofFn]
      have same : ((fun x : Nat => mkRat (Int.ofNat x) (2^D)) ∘ fun i : Fin N => count (p' i)) =
          (fun i : Fin N => ratWeight (p i)) := by
        funext i
        exact ratWeight_lift (item_le_boundedCoverDepth depth n N i) (p i)
      rw [same]

end FairPrefixMasks
