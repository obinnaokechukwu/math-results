module

public import DoubleCritical.IncidencePlane
public import Mathlib.Data.Finset.Card

/-! # Palette locality (§6.2)
A vertex at distance two from a root in the incidence graph has at most one
common neighbor with it. Thus it only needs to avoid one prescribed palette
plus the opposite-side default palette. The finite nine-name choice below
provides three remaining groups. -/

@[expose] public section

namespace DoubleCritical.IncidencePlane

universe u
variable {E : Type u} [Field E]

theorem common_point_unique {l m : Line E} {p q : Point E}
    (hlm : l ≠ m) (hpl : Incident p l) (hql : Incident q l)
    (hpm : Incident p m) (hqm : Incident q m) : p = q := by
  by_contra hpq
  exact hlm (common_line_unique hpq hpl hql hpm hqm)

omit [Field E] in
/-- Two forbidden group sets of size at most three leave at least three of
the nine groups. The choice is a new triple disjoint from both. -/
theorem three_remaining_groups (U V : Finset (Fin 9))
    (hu : U.card ≤ 3) (hv : V.card ≤ 3) :
    ∃ W : Finset (Fin 9), W.card = 3 ∧ Disjoint W U ∧ Disjoint W V := by
  classical
  let S : Finset (Fin 9) := Finset.univ \ (U ∪ V)
  have hU : (U ∪ V).card ≤ 6 :=
    (Finset.card_union_le U V).trans (by omega)
  have hS : 3 ≤ S.card := by
    have hc := Finset.card_sdiff_of_subset (Finset.subset_univ (U ∪ V))
    change (Finset.univ \ (U ∪ V)).card = _ at hc
    rw [Finset.card_univ, Fintype.card_fin] at hc
    change 3 ≤ (Finset.univ \ (U ∪ V)).card
    omega
  obtain ⟨W, hWS, hcard⟩ := Finset.exists_subset_card_eq hS
  refine ⟨W, hcard, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  · intro x hx hxu
    exact (Finset.mem_sdiff.mp (hWS hx)).2 (Finset.mem_union_left _ hxu)
  · intro x hx hxv
    exact (Finset.mem_sdiff.mp (hWS hx)).2 (Finset.mem_union_right _ hxv)

end DoubleCritical.IncidencePlane
