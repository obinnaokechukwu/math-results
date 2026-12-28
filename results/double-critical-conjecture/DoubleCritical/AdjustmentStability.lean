module

public import DoubleCritical.MarkedLevelAdjustment

/-! # Robustness of marked-level adjustments (§5.1).
An unmarked vertex is altered in at most one level. Thus a pair of distinct
unmarked vertices loses at most two of its original four separating
levels. For any pair of adjusted levels, all newly intersecting vertices
are among the marks or one of the two adjustment sets, a total ≤3h. -/

@[expose] public section

namespace DoubleCritical.MarkedAdjustment

universe u v
variable {V : Type u} {P : Type v} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

structure FamilyData (M : Finset V) (p h : ℕ) where
  original : P → Finset V
  trace : P → Finset V
  adjusted : P → Finset V
  changed : P → Finset V
  size : ∀ i, (adjusted i).card=p
  markedTrace : ∀ i, adjusted i ∩ M=trace i
  changedBound : ∀ i, (changed i).card≤h
  untouched : ∀ i x, x∉M → x∉changed i → (x∈adjusted i ↔ x∈original i)
  pairwiseFresh : ∀ i j, i≠j → Disjoint (changed i) (changed j)

namespace FamilyData

variable {M : Finset V} {p h : ℕ} (F : FamilyData (P:=P) M p h)

omit [Fintype V] in
theorem changedIndices_card_le_one (x : V) :
    (Finset.univ.filter (fun i => x∈F.changed i)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hne
  exact Finset.disjoint_left.mp (F.pairwiseFresh i j hne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

noncomputable def separatingOriginal (x y : V) : Finset P := by
  classical
  exact Finset.univ.filter (fun i => x∈F.original i ∧ y∉F.original i)

noncomputable def separatingAdjusted (x y : V) : Finset P := by
  classical
  exact Finset.univ.filter (fun i => x∈F.adjusted i ∧ y∉F.adjusted i)

omit [Fintype V] in
/-- The four-separator guarantee loses at most two levels for an unmarked
ordered pair, preserving the required two choices. -/
theorem two_separators_after_adjustment {x y : V} (hx : x∉M) (hy : y∉M)
    (hfour : 4≤(F.separatingOriginal x y).card) :
    2≤(F.separatingAdjusted x y).card := by
  classical
  let U := Finset.univ.filter (fun i => x∈F.changed i)
  let W := Finset.univ.filter (fun i => y∈F.changed i)
  have hU : U.card≤1 := F.changedIndices_card_le_one x
  have hW : W.card≤1 := F.changedIndices_card_le_one y
  have hbad : (U∪W).card≤2 := (Finset.card_union_le U W).trans (by omega)
  have hsub : F.separatingOriginal x y \ (U∪W) ⊆ F.separatingAdjusted x y := by
    intro i hi
    have ho := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    have hn := (Finset.mem_sdiff.mp hi).2
    have hxi : x∉F.changed i := fun he =>
      hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    have hyi : y∉F.changed i := fun he =>
      hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (F.untouched i x hx hxi).mpr ho.1, fun he => ho.2 ((F.untouched i y hy hyi).mp he)⟩
  have hc := Finset.card_le_card_sdiff_add_card (s:=F.separatingOriginal x y) (t:=U∪W)
  have hs := Finset.card_le_card hsub
  omega

omit [Fintype V] [Fintype P] [DecidableEq P] in
theorem adjusted_intersection_subset (i j : P) :
    F.adjusted i ∩ F.adjusted j ⊆ ((F.original i ∩ F.original j) ∪ M) ∪ F.changed i ∪ F.changed j := by
  classical
  intro x hx
  by_cases hm : x∈M
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
  · by_cases hi : x∈F.changed i
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
    · by_cases hj : x∈F.changed j
      · exact Finset.mem_union_right _ hj
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨(F.untouched i x hm hi).mp (Finset.mem_inter.mp hx).1,
            (F.untouched j x hm hj).mp (Finset.mem_inter.mp hx).2⟩)))

omit [Fintype V] [Fintype P] [DecidableEq P] in
theorem adjusted_intersection_card_le (hM : M.card≤h) (i j : P) :
    (F.adjusted i ∩ F.adjusted j).card≤(F.original i ∩ F.original j).card+3*h := by
  have hsub := Finset.card_le_card (F.adjusted_intersection_subset i j)
  have h₁ := Finset.card_union_le (F.original i ∩ F.original j) M
  have h₂ := Finset.card_union_le ((F.original i ∩ F.original j)∪M) (F.changed i)
  have h₃ := Finset.card_union_le (((F.original i ∩ F.original j)∪M)∪F.changed i) (F.changed j)
  have hi := F.changedBound i
  have hj := F.changedBound j
  omega

end FamilyData

end DoubleCritical.MarkedAdjustment
