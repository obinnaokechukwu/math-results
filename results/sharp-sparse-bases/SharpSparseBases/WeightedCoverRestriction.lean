module
public import SharpSparseBases.WeightedCoverAssembly
import Mathlib.Tactic

/-! # Current-request subtype and single-cell branch -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [DecidableEq C] [DecidableEq X] [DecidableEq Y] [∀ i,DecidableEq (Z i)]

omit [DecidableEq X] [DecidableEq Y] [∀ i,DecidableEq (Z i)] in
/-- A branch solved on the exact subtype of currently unserved requests
returns a genuine subset of those requests, with unchanged cardinality. -/
theorem grid_lift_current_step (E : C→Finset (GridCell X Y Z)) (T : Finset C)
    (W : Fin (d+1)→ℝ) (budget : ℝ)
    (h : ∃ B : GridBox X Y Z,∃ U : Finset ↥T,
      U.Nonempty ∧ B.covers (fun c : ↥T=>E c.val) U ∧ B.cost W≤(U.card:ℝ)*budget) :
    ∃ (B : GridBox X Y Z) (U : Finset C),
      U⊆T ∧ U.Nonempty ∧ B.covers E U ∧ B.cost W≤(U.card:ℝ)*budget := by
  classical
  obtain ⟨B,U,hU,hB,hc⟩ := h
  let S := U.image Subtype.val
  refine ⟨B,S,?_,hU.image _,?_,?_⟩
  · intro c hc'
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hc'
    exact a.property
  · intro c hc'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc'
    exact hB a ha
  · unfold S
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hc

omit [DecidableEq C] [DecidableEq X] [DecidableEq Y] [∀ i,DecidableEq (Z i)] in
/-- Replacing a request by a subfamily preserves all actual purchased
coverage when it is lifted back to the original input. -/
theorem grid_cover_of_subrelations (E E' : C→Finset (GridCell X Y Z))
    (hsub : ∀ c,E' c⊆E c) (B : GridBox X Y Z) (U : Finset C)
    (hB : B.covers E' U) : B.covers E U := by
  intro c hc
  obtain ⟨p,hp,hm⟩ := hB c hc
  exact ⟨p,hsub c hp,hm⟩

omit [DecidableEq C] in
/-- Source test for a very highly marked single cell. If none passes,
the remaining actual branch receives the exact global multiplicity cap. -/
theorem grid_single_dispatch [Fintype C] (E : C→Finset (GridCell X Y Z))
    (W : Fin (d+1)→ℝ) (M L budget : ℝ) (hM : 1≤M)
    (hW : ∀ i,W i≤M) (hL : 0<L) (hb : 1/L^2≤budget)
    (other : (∀ p,(Marks E p).card < (d+2:ℕ)*M*L^2) →
      ∃ B : GridBox X Y Z,∃ U : Finset C,U.Nonempty ∧ B.covers E U ∧ B.cost W≤(U.card:ℝ)*budget) :
    ∃ B : GridBox X Y Z,∃ U : Finset C,U.Nonempty ∧ B.covers E U ∧ B.cost W≤(U.card:ℝ)*budget := by
  classical
  by_cases h : ∃ p : GridCell X Y Z,(d+2:ℕ)*M*L^2≤(Marks E p).card
  · obtain ⟨p,hp⟩ := h
    obtain ⟨B,hB,hpos,hcost⟩ := grid_single_cell_step E p W M L hM hW hL hp
    refine ⟨B,Marks E p,Finset.card_pos.mp hpos,hB,hcost.trans ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hb) (by positivity)
  · apply other
    intro p
    exact lt_of_not_ge (fun hp=>h ⟨p,hp⟩)

end SharpSparseBases
