module

public import BalancedOrderedRateTree

@[expose] public section

/-! True generated leaf counts lie in the required integer quarter bounds. -/

namespace TwoTapes.BalancedRateWindows

def boundedRateLabels (half limit : Nat) : (d : Nat) → RateLabels half d → Prop
  | 0, .leaf => True
  | d + 1, .node label children =>
    label ≤ limit ∧ ∀ i, boundedRateLabels half limit d (children i)

/-- A total index for the logical command function, using a legal default
only outside the actual chronological tree leaf list. -/
def generatedLeafPop (half unit d : Nat) (tree : RateLabels half d) (leaf : Nat) : Nat :=
  (((orderedLeafPops half unit d tree ((2 * (2 * half) : Nat) : Int))[leaf]?).getD
    (((2 * half) * unit : Nat) : Int)).toNat

private theorem constant_leaf_lengths (n q : Nat) :
    (List.ofFn (fun _ : Fin n => q)).sum = n * q := by
  induction n with
  | zero => simp [List.ofFn_zero]
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons, ih, Nat.succ_mul]
    ac_rfl

/-- The ordered root list has exactly b^d leaves; the fallback is never
touched for a real in-range tree leaf. -/
theorem ordered_leaf_pops_length (half unit d : Nat) (tree : RateLabels half d) (base : Int) :
    (orderedLeafPops half unit d tree base).length = (2 * half) ^ d := by
  induction d generalizing base with
  | zero =>
    cases tree
    simp [orderedLeafPops]
  | succ d ih =>
    cases tree with
    | node label children =>
      simp only [orderedLeafPops, List.length_flatMap, List.map_ofFn, Function.comp_def, ih,
        constant_leaf_lengths, Nat.pow_succ]
      ac_rfl

/-- Bounds propagate to every actual leaf with a reserve of at most
one label-radius per remaining level. No assumption on individual
final populations is used. -/
theorem ordered_leaf_population_of_rate_reserve (half unit d limit : Nat)
    (tree : RateLabels half d) (base : Int) (hLabels : boundedRateLabels half limit d tree)
    (hLow : ((2 * half : Nat) : Int) + (d : Int) * (limit : Int) ≤ base)
    (hHigh : base + (d : Int) * (limit : Int) ≤ ((3 * (2 * half) : Nat) : Int))
    (pop : Int) (hPop : pop ∈ orderedLeafPops half unit d tree base) :
    (((2 * half) * unit : Nat) : Int) ≤ pop ∧ pop ≤ ((3 * ((2 * half) * unit) : Nat) : Int) := by
  induction d generalizing base with
  | zero =>
    cases tree
    have he : pop = (unit : Int) * base := by simpa [orderedLeafPops] using hPop
    subst pop
    have hl0 : ((2 * half : Nat) : Int) ≤ base := by simpa using hLow
    have hh0 : base ≤ ((3 * (2 * half) : Nat) : Int) := by simpa using hHigh
    constructor
    · calc
        _ = (unit : Int) * ((2 * half : Nat) : Int) := by rw [Int.natCast_mul, Int.mul_comm]
        _ ≤ _ := Int.mul_le_mul_of_nonneg_left hl0 (Int.natCast_nonneg _)
    · calc
        _ ≤ (unit : Int) * ((3 * (2 * half) : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_left hh0 (Int.natCast_nonneg _)
        _ = _ := by simp only [Int.natCast_mul]; ac_rfl
  | succ d ih =>
    cases tree with
    | node label children =>
      have hLocal : label ≤ limit ∧ ∀ i, boundedRateLabels half limit d (children i) := hLabels
      change pop ∈ (List.ofFn (fun j : Fin (2 * half) => j)).flatMap
        (fun j => orderedLeafPops half unit d (children j) (childRateNumerator half base label j.val))
        at hPop
      obtain ⟨j, _, hChild⟩ := List.mem_flatMap.mp hPop
      have hRateLabel : (label : Int) ≤ (limit : Int) := Int.ofNat_le.mpr hLocal.1
      have hStep : base - (limit : Int) ≤ childRateNumerator half base label j.val ∧
          childRateNumerator half base label j.val ≤ base + (limit : Int) := by
        unfold childRateNumerator
        by_cases hHalf : j.val < half
        · simp only [ite_eq_left hHalf, Int.mul_one]
          constructor <;> omega
        · simp only [ite_eq_right hHalf, Int.mul_neg_one]
          constructor <;> omega
      have hDepth : ((d + 1 : Nat) : Int) * (limit : Int) =
          (d : Int) * (limit : Int) + (limit : Int) := by
        rw [Int.natCast_add_one, Int.add_mul, Int.one_mul]
      have hCLow : ((2 * half : Nat) : Int) + (d : Int) * (limit : Int) ≤
          childRateNumerator half base label j.val := by omega
      have hCHigh : childRateNumerator half base label j.val + (d : Int) * (limit : Int) ≤
          ((3 * (2 * half) : Nat) : Int) := by omega
      exact ih (children j) (childRateNumerator half base label j.val) (hLocal.2 j)
        hCLow hCHigh hChild

/-- With root numerator 2b, total path swing at most b gives the actual
generated populations between one quarter and three quarters per leaf. -/
theorem root_ordered_leaf_population_quarters (half unit d limit : Nat)
    (tree : RateLabels half d) (hLabels : boundedRateLabels half limit d tree)
    (hSwing : d * limit ≤ 2 * half) (pop : Int)
    (hPop : pop ∈ orderedLeafPops half unit d tree ((2 * (2 * half) : Nat) : Int)) :
    (((2 * half) * unit : Nat) : Int) ≤ pop ∧ pop ≤ ((3 * ((2 * half) * unit) : Nat) : Int) := by
  have hSwingI : (d : Int) * (limit : Int) ≤ ((2 * half : Nat) : Int) := by
    rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr hSwing
  have hLow : ((2 * half : Nat) : Int) + (d : Int) * (limit : Int) ≤
      ((2 * (2 * half) : Nat) : Int) := by omega
  have hHigh : ((2 * (2 * half) : Nat) : Int) + (d : Int) * (limit : Int) ≤
      ((3 * (2 * half) : Nat) : Int) := by omega
  exact ordered_leaf_population_of_rate_reserve half unit d limit tree _ hLabels hLow hHigh pop hPop

/-- The actual total input schedule can use these bounded natural pop
counts, without truncating any true leaf value to zero. -/
theorem generated_leaf_pop_quarters (half unit d limit : Nat)
    (tree : RateLabels half d) (hLabels : boundedRateLabels half limit d tree)
    (hSwing : d * limit ≤ 2 * half) (leaf : Nat) :
    (2 * half) * unit ≤ generatedLeafPop half unit d tree leaf ∧
      generatedLeafPop half unit d tree leaf ≤ 3 * ((2 * half) * unit) := by
  let q := (2 * half) * unit
  let rows := orderedLeafPops half unit d tree ((2 * (2 * half) : Nat) : Int)
  let x := (rows[leaf]?).getD (q : Int)
  have hb : (q : Int) ≤ x ∧ x ≤ ((3 * q : Nat) : Int) := by
    cases hx : rows[leaf]? with
    | none =>
      change (q : Int) ≤ (rows[leaf]?).getD (q : Int) ∧
        (rows[leaf]?).getD (q : Int) ≤ ((3 * q : Nat) : Int)
      rw [hx]
      simp only [Option.getD_none]
      constructor <;> omega
    | some pop =>
      change (q : Int) ≤ (rows[leaf]?).getD (q : Int) ∧
        (rows[leaf]?).getD (q : Int) ≤ ((3 * q : Nat) : Int)
      rw [hx]
      exact root_ordered_leaf_population_quarters half unit d limit tree hLabels hSwing pop
        (List.mem_of_getElem? hx)
  have hExact : (x.toNat : Int) = x :=
    Int.toNat_of_nonneg (Int.le_trans (Int.natCast_nonneg _) hb.1)
  change q ≤ x.toNat ∧ x.toNat ≤ 3 * q
  constructor <;> omega

theorem generated_leaf_is_actual {half unit d : Nat} (tree : RateLabels half d) (leaf : Nat)
    (hLeaf : leaf < (2 * half) ^ d) :
    let L := orderedLeafPops half unit d tree ((2 * (2 * half) : Nat) : Int)
    let h := (ordered_leaf_pops_length half unit d tree _).symm ▸ hLeaf
    generatedLeafPop half unit d tree leaf = ((L[leaf]'h).toNat) := by
  let L := orderedLeafPops half unit d tree ((2 * (2 * half) : Nat) : Int)
  have hL : leaf < L.length :=
    Nat.lt_of_lt_of_eq hLeaf (ordered_leaf_pops_length half unit d tree _).symm
  change ((L[leaf]?).getD (((2 * half) * unit : Nat) : Int)).toNat = (L[leaf]'hL).toNat
  rw [List.getElem?_eq_getElem hL] <;> rfl

end TwoTapes.BalancedRateWindows
