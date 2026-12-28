module

public import DoubleCritical.IndependentExposure
public import Mathlib.Data.Fintype.Option

/-! # Count all bounded-size foreign-bin lists, without assuming an
ordering of the finite type or using an unverified combinatorial bound.
A list of at most u indices can be built by u insertion-or-skip steps;
each step has |α|+1 possibilities. Repetitions only overcount. -/

@[expose] public section
namespace DoubleCritical.FiniteExposure

noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

def smallSets (u : ℕ) : Finset (Finset α) :=
  (Finset.univ : Finset α).powerset.filter (fun S=>S.card≤u)

omit [DecidableEq α] in
theorem mem_smallSets (S : Finset α) (u : ℕ) : S∈smallSets u ↔ S.card≤u := by
  simp [smallSets]

def insertOrSkip (a : Option α) (S : Finset α) : Finset α :=
  match a with
  | none=>S
  | some x=>insert x S

theorem smallSets_step (u : ℕ) :
    (smallSets (α:=α) (u+1))⊆
      ((Finset.univ : Finset (Option α)) ×ˢ smallSets u).image
        (fun x=>insertOrSkip x.1 x.2) := by
  intro S hS
  have hcard := (mem_smallSets S (u+1)).mp hS
  by_cases hz : S=∅
  · subst S
    exact Finset.mem_image.mpr ⟨(none,∅),Finset.mem_product.mpr
      ⟨Finset.mem_univ _,(mem_smallSets ∅ u).mpr (by simp)⟩,rfl⟩
  · obtain ⟨a,ha⟩ := Finset.ne_empty_iff_nonempty.mp hz
    have he : (S.erase a).card≤u := by
      rw [Finset.card_erase_of_mem ha]
      omega
    exact Finset.mem_image.mpr ⟨(some a,S.erase a),Finset.mem_product.mpr
      ⟨Finset.mem_univ _,(mem_smallSets _ _).mpr he⟩,Finset.insert_erase ha⟩

theorem smallSets_card_le (u : ℕ) :
    (smallSets (α:=α) u).card≤(1+Fintype.card α)^u := by
  induction u with
  | zero =>
    have he : smallSets (α:=α) 0 = {∅} := by
      ext S
      rw [mem_smallSets,Finset.mem_singleton]
      simp
    simp [he]
  | succ u ih =>
    calc
      _ ≤ (((Finset.univ : Finset (Option α)) ×ˢ smallSets u).image
        (fun x=>insertOrSkip x.1 x.2)).card := Finset.card_le_card (smallSets_step u)
      _ ≤ ((Finset.univ : Finset (Option α)) ×ˢ smallSets u).card := Finset.card_image_le
      _ = (1+Fintype.card α)*(smallSets (α:=α) u).card := by
        rw [Finset.card_product,Finset.card_univ,Fintype.card_option,Nat.add_comm 1]
      _ ≤ (1+Fintype.card α)*(1+Fintype.card α)^u := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ']

end
end DoubleCritical.FiniteExposure
