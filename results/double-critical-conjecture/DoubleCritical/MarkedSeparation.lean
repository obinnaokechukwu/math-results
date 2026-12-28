module

public import DoubleCritical.AdjustmentStability

/-! # Ordered mark/pair separation (§5.1).
The marked-to-unmarked direction retains the original omissions among
the six singleton-trace reservations, except for at most one adjustment.
The reverse direction uses the abundance of original levels relative
to the number of traces containing the mark. -/

@[expose] public section

namespace DoubleCritical.MarkedAdjustment

universe u v
variable {V : Type u} {P : Type v} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
namespace FamilyData

variable {M : Finset V} {p h : ℕ} (F : FamilyData (P:=P) M p h)

omit [Fintype V] [Fintype P] [DecidableEq P] in
theorem mark_mem_adjusted_iff {x : V} (hx : x∈M) (i : P) :
    x∈F.adjusted i ↔ x∈F.trace i := by
  rw [← F.markedTrace i]
  simp [hx]

omit [Fintype V] in
theorem marked_to_unmarked_separators {x y : V} (hx : x∈M) (hy : y∉M)
    (R : Finset P) (hR : 4≤R.card)
    (hmark : ∀ i∈R,x∈F.trace i)
    (homit : ∀ i∈R,y∉F.original i) :
    3≤(F.separatingAdjusted x y).card := by
  classical
  let U := Finset.univ.filter (fun i => y∈F.changed i)
  have hc : U.card≤1 := F.changedIndices_card_le_one y
  have hsub : R \ U ⊆ F.separatingAdjusted x y := by
    intro i hi
    have hr := (Finset.mem_sdiff.mp hi).1
    have hu : y∉F.changed i := fun he =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(F.mark_mem_adjusted_iff hx i).mpr (hmark i hr),
      fun he => homit i hr ((F.untouched i y hy hu).mp he)⟩
  have hcard := Finset.card_le_card_sdiff_add_card (s:=R) (t:=U)
  have hs := Finset.card_le_card hsub
  omega

omit [Fintype V] in
theorem unmarked_to_marked_separators {x y : V} (hx : x∉M) (hy : y∈M)
    (a b : ℕ) (hlevels : a≤(Finset.univ.filter (fun i => x∈F.original i)).card)
    (htrace : (Finset.univ.filter (fun i => y∈F.trace i)).card≤b)
    (hgap : b+3≤a) :
    2≤(F.separatingAdjusted x y).card := by
  classical
  let R := Finset.univ.filter (fun i => x∈F.original i)
  let U := Finset.univ.filter (fun i => x∈F.changed i)
  let W := Finset.univ.filter (fun i => y∈F.trace i)
  have hu : U.card≤1 := F.changedIndices_card_le_one x
  have huv : (U∪W).card≤1+b := (Finset.card_union_le U W).trans
    (Nat.add_le_add hu (show W.card ≤ b from htrace))
  have hsub : R \ (U∪W) ⊆ F.separatingAdjusted x y := by
    intro i hi
    have hr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    have hn := (Finset.mem_sdiff.mp hi).2
    have hxi : x∉F.changed i := fun he => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    have hyi : y∉F.trace i := fun he => hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(F.untouched i x hx hxi).mpr hr,
      fun he => hyi ((F.mark_mem_adjusted_iff hy i).mp he)⟩
  have hcard := Finset.card_le_card_sdiff_add_card (s:=R) (t:=U∪W)
  have hs := Finset.card_le_card hsub
  have ha : a≤R.card := hlevels
  omega

omit [Fintype V] [DecidableEq P] in
theorem distinct_marks_separators {x y : V} (hx : x∈M) (hy : y∈M) (hne : x≠y)
    (R : Finset P) (hR : 2≤R.card) (htrace : ∀ i∈R,F.trace i={x}) :
    2≤(F.separatingAdjusted x y).card := by
  classical
  have hsub : R ⊆ F.separatingAdjusted x y := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(F.mark_mem_adjusted_iff hx i).mpr (by rw [htrace i hi]; simp),
      fun he => hne.symm (by have hm := (F.mark_mem_adjusted_iff hy i).mp he; simpa [htrace i hi] using hm)⟩
  exact hR.trans (Finset.card_le_card hsub)

end FamilyData

end DoubleCritical.MarkedAdjustment
