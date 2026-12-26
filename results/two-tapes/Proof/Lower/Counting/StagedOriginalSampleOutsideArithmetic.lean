module

public import StagedOriginalSamplePopCore

@[expose] public section

/-! Exact original pure outside sample arithmetic, without old staged command or machine dependencies. -/

namespace TwoTapes.StagedDecoder

open TwoTapes.BalancedRateWindows

theorem complete_sample_labels_bounded {κ half d r : Nat}
    (sample : LabelTreeSample half (Fin κ → Fin r) d) (i : Fin κ) :
    boundedRateLabels half r d (labelTreeToRates half (fun z => (z i).val) d sample) := by
  induction d with
  | zero => exact True.intro
  | succ k ih =>
    change (sample.1 i).val ≤ r ∧ ∀ j, boundedRateLabels half r k
      (labelTreeToRates half (fun z : Fin κ → Fin r => (z i).val) k (sample.2 j))
    exact ⟨Nat.le_of_lt (sample.1 i).isLt, fun j => ih (sample.2 j)⟩

def sampleOutsideContext {κ half target d r : Nat} (loc : FixedRateLocation half target d)
    (outside : OutsideLabelSample (Fin κ → Fin r) loc) (i : Fin κ) : OutsideRateContext half target d :=
  outsideSampleToRateContext (fun z => (z i).val) loc outside

def sampleBeforePops {κ half target d r : Nat} (loc : FixedRateLocation half target d)
    (outside : OutsideLabelSample (Fin κ → Fin r) loc) (unit : Nat) (i : Fin κ) : Nat :=
  (outsidePrefixPops (sampleOutsideContext loc outside i) unit ((2 * (2 * half) : Nat) : Int)).sum.toNat

def sampleInheritedRate {κ half target d r : Nat} (loc : FixedRateLocation half target d)
    (outside : OutsideLabelSample (Fin κ → Fin r) loc) (i : Fin κ) : Nat :=
  (outsideEntryRate (sampleOutsideContext loc outside i) ((2 * (2 * half) : Nat) : Int)).toNat

private theorem outside_entry_range {κ half target d r : Nat}
    (loc : FixedRateLocation half target d)
    (outside : OutsideLabelSample (Fin κ → Fin r) loc) (i : Fin κ) (base : Int) :
    let value := outsideEntryRate (sampleOutsideContext loc outside i) base
    base - (d : Int) * (r : Int) ≤ value ∧ value ≤ base + (d : Int) * (r : Int) := by
  induction loc generalizing base with
  | here =>
    change base - (target : Int) * (r : Int) ≤ base ∧ base ≤ base + (target : Int) * (r : Int)
    have h := Int.mul_nonneg (Int.natCast_nonneg target) (Int.natCast_nonneg r)
    omega
  | @child k slot below ih =>
    let step := childRateNumerator half base (outside.1 i).val slot.val
    have hLab : ((outside.1 i).val : Int) ≤ (r : Int) :=
      Int.ofNat_le.mpr (Nat.le_of_lt (outside.1 i).isLt)
    have hLab0 := Int.natCast_nonneg (outside.1 i).val
    have hStep : base - (r : Int) ≤ step ∧ step ≤ base + (r : Int) := by
      change base - (r : Int) ≤ childRateNumerator half base (outside.1 i).val slot.val ∧
        childRateNumerator half base (outside.1 i).val slot.val ≤ base + (r : Int)
      unfold childRateNumerator
      by_cases h : slot.val < half
      · simp only [ite_eq_left h, Int.mul_one]
        omega
      · simp only [ite_eq_right h, Int.mul_neg_one]
        omega
    let value := outsideEntryRate (sampleOutsideContext below outside.2.2 i) step
    have hTail : step - (k : Int) * (r : Int) ≤ value ∧ value ≤ step + (k : Int) * (r : Int) :=
      ih outside.2.2 step
    change base - ((k + 1 : Nat) : Int) * (r : Int) ≤ value ∧
      value ≤ base + ((k + 1 : Nat) : Int) * (r : Int)
    simp only [Int.natCast_add_one, Int.add_mul, Int.one_mul]
    omega

private theorem nonnegative_int_sum (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [List.sum_cons]
    have hx := h x List.mem_cons_self
    have hTail := ih (fun z hz => h z (List.mem_cons_of_mem x hz))
    omega

/-- Both fixed outside quantities are genuine nonnegative integer data.
Their values depend only on the outside sample, not on the witness used
to see that its chronological leaves occur in the whole tree. -/
theorem actual_sample_outside_values_exact {κ half target d r : Nat}
    (loc : FixedRateLocation half target d)
    (outside : OutsideLabelSample (Fin κ → Fin r) loc)
    (inside : LabelTreeSample half (Fin κ → Fin r) target)
    (unit : Nat) (hSwing : d * r ≤ 2 * half) (i : Fin κ) :
    (outsidePrefixPops (sampleOutsideContext loc outside i) unit ((2 * (2 * half) : Nat) : Int)).sum =
      (sampleBeforePops loc outside unit i : Int) ∧
    outsideEntryRate (sampleOutsideContext loc outside i) ((2 * (2 * half) : Nat) : Int) =
      (sampleInheritedRate loc outside i : Int) := by
  let ctx := sampleOutsideContext loc outside i
  let center : Int := ((2 * (2 * half) : Nat) : Int)
  let replacement := labelTreeToRates half (fun z : Fin κ → Fin r => (z i).val) target inside
  let tree := fillRateContext ctx replacement
  let prefixRows := outsidePrefixPops ctx unit center
  have hMaterial : labelTreeToRates half (fun z : Fin κ → Fin r => (z i).val) d
      (joinLabelSample loc (outside, inside)) = tree :=
    joined_sample_is_context_fill (fun z : Fin κ → Fin r => (z i).val) loc (outside, inside)
  have hTree : boundedRateLabels half r d tree := by
    rw [← hMaterial]
    exact complete_sample_labels_bounded (joinLabelSample loc (outside, inside)) i
  obtain ⟨right, hRows⟩ := filled_rate_tree_ordered_split ctx replacement unit center
  have hSum : 0 ≤ prefixRows.sum := by
    apply nonnegative_int_sum
    intro x hx
    have hMember : x ∈ orderedLeafPops half unit d tree center := by
      rw [show orderedLeafPops half unit d tree center =
        prefixRows ++ orderedLeafPops half unit target replacement (outsideEntryRate ctx center) ++ right
        from hRows]
      simp only [List.mem_append]
      exact Or.inl (Or.inl hx)
    exact Int.le_trans (Int.natCast_nonneg _)
      (root_ordered_leaf_population_quarters half unit d r tree hTree hSwing x hMember).1
  have hSwingI : (d : Int) * (r : Int) ≤ ((2 * half : Nat) : Int) := by
    rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr hSwing
  have hBaseRange := outside_entry_range loc outside i center
  have hCenter : ((2 * half : Nat) : Int) ≤ center := by dsimp only [center]; omega
  have hZero : (0 : Int) ≤ ((2 * half : Nat) : Int) := Int.natCast_nonneg _
  have hBaseNonneg : 0 ≤ outsideEntryRate ctx center := by
    have hBaseLower : center - (d : Int) * (r : Int) ≤ outsideEntryRate ctx center := hBaseRange.1
    omega
  exact ⟨(Int.toNat_of_nonneg hSum).symm, (Int.toNat_of_nonneg hBaseNonneg).symm⟩

end TwoTapes.StagedDecoder
