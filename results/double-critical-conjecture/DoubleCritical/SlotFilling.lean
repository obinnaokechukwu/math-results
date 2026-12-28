module

public import DoubleCritical.ProductBaseReindex
import Lean.Elab.Tactic.Omega

/-! Finite padding in §7: once a uniform R bounds all bit counts in
the local product constructions, the unused R-1 indices are exactly
the surplus copies. This constructs the required bijection for every
selected old factor, including the case of zero surplus. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem otherCopies_card (i : I) :
    Fintype.card (OtherCopies i) = Fintype.card I-1 := by
  change Fintype.card {j : I // ¬j=i}=_
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]

theorem slots_card {b : ℕ} (width : Fin b→ℕ) (extra : ℕ) :
    Fintype.card (Slots width extra) = (∑ g, width g)+extra := by
  simp [Slots,Fintype.card_sigma]

def surplusSlots {b : ℕ} (width : Fin b→ℕ) : ℕ :=
    Fintype.card I-1-(∑ g,width g)

noncomputable def fillSlotsEquiv {b : ℕ} (width : Fin b→ℕ) (i : I)
    (h : (∑ g,width g)+1≤Fintype.card I) :
    Slots width (surplusSlots (I:=I) width) ≃ OtherCopies i :=
  Fintype.equivOfCardEq (by
    rw [slots_card,otherCopies_card]
    unfold surplusSlots
    omega)

end DoubleCritical.ProductIsolation
