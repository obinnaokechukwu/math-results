module

public import WindowBits

import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set

@[expose] public section

/-! An independent single-fiber count for arbitrary embedded bit positions. -/

namespace TwoTapes.WindowList

private abbrev FreeSlots {k n : Nat} (e : Fin k ↪ Fin n) := {j : Fin n // j ∉ Set.range e}

private noncomputable def splitCoords {k n : Nat} (e : Fin k ↪ Fin n) :
    Fin k ⊕ FreeSlots e ≃ Fin n := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

private noncomputable def splitBits {k n : Nat} (e : Fin k ↪ Fin n) :
    Bits n ≃ Bits k × Word (FreeSlots e) :=
  ((splitCoords e).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem splitBits_fst {k n : Nat} (e : Fin k ↪ Fin n) (x : Bits n) :
    (splitBits e x).1 = restrict e x := rfl

/-- The fiber of the prescribed projection is exactly the freely chosen
bits outside the image. No larger event-sum or independence premise. -/
private noncomputable def restrictFiberEquiv {k n : Nat} (e : Fin k ↪ Fin n) (w : Bits k) :
    {x : Bits n // restrict e x = w} ≃ Word (FreeSlots e) := by
  let E := splitBits e
  refine {
    toFun := fun x => (E x.val).2
    invFun := fun c => ⟨E.symm (w,c), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [← splitBits_fst, E.apply_symm_apply]
  · intro x
    apply Subtype.ext
    change E.symm (w, (E x.val).2) = x.val
    have hbase : (E x.val).1 = w := (splitBits_fst e x.val).trans x.property
    have hpair : (w, (E x.val).2) = E x.val := Prod.ext hbase.symm rfl
    rw [hpair, E.symm_apply_apply]
  · intro c
    change (E (E.symm (w,c))).2 = c
    rw [E.apply_symm_apply]

/-- Fixing the bits at any embedded positions leaves exactly the expected
number of free completions; the embedding can be different for each guess. -/
theorem count_restrict_fiber {k n : Nat} (e : Fin k ↪ Fin n) (w : Bits k) :
    countWhere (fun x : Bits n => restrict e x = w) = 2 ^ (n - k) := by
  classical
  have hFree : Fintype.card (FreeSlots e) = n - k := by
    change Fintype.card {j : Fin n // ¬ (j ∈ Set.range e)} = n - k
    rw [Fintype.card_subtype_compl, Fintype.card_range e, Fintype.card_fin, Fintype.card_fin]
  let countInst : Fintype {x : Bits n // restrict e x = w} :=
    @Subtype.fintype (Bits n) (fun x => restrict e x = w)
      (fun x => Classical.propDecidable (restrict e x = w)) inferInstance
  unfold countWhere
  change @Fintype.card {x : Bits n // restrict e x = w} countInst = _
  have hcard :=
    @Fintype.card_congr {x : Bits n // restrict e x = w} (Word (FreeSlots e))
      countInst inferInstance (restrictFiberEquiv e w)
  rw [hcard]
  change Fintype.card (FreeSlots e → Bool) = _
  rw [Fintype.card_fun, Fintype.card_bool, hFree]

end TwoTapes.WindowList
