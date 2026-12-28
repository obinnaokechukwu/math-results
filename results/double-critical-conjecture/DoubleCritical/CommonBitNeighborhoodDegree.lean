module

public import DoubleCritical.CommonBitExtension
public import DoubleCritical.SlotFilling

/-! The common bit extension sees every vertex in every other old copy.
This counts those vertices without assuming any final cube schedule. -/

@[expose] public section
namespace DoubleCritical.ProductIsolation

variable {I V : Type*} [DecidableEq I]

theorem commonBitNeighborhood_other_copy_mem
    (F : SimpleGraph V) (β : V→Bool) (i j : I) (x : V) (b : Bool)
    (h : j≠i) : (j,x)∈commonBitNeighborhood F i β b := by
  change (j,x)∈transportNeighborhood (splitCopyIso F i).symm
    (joinExtensionNeighborhood (bitNeighborhood β)) b
  refine ⟨splitCopyIso F i (j,x),?_,RelIso.symm_apply_apply _ _⟩
  rw [splitCopyIso_right F i j x h]
  change ((⟨j,h⟩,x) : OtherCopies i × V) ∈ (Set.univ : Set (OtherCopies i × V))
  exact Set.mem_univ _

variable [Fintype I] [Fintype V]

theorem commonBitNeighborhood_card_lower
    (F : SimpleGraph V) (β : V→Bool) (i : I) (b : Bool) :
    (Fintype.card I-1)*Fintype.card V ≤ (commonBitNeighborhood F i β b).ncard := by
  let S : Set (I×V) := commonBitNeighborhood F i β b
  let f : OtherCopies i×V→S := fun z =>
    ⟨(z.1.val,z.2),commonBitNeighborhood_other_copy_mem F β i z.1.val z.2 b z.1.property⟩
  have hf : Function.Injective f := by
    intro x y he
    have hp : (x.1.val,x.2)=(y.1.val,y.2) :=
      congrArg (fun z : S => z.val) he
    exact Prod.ext (Subtype.ext (congrArg (fun z : I×V => z.1) hp))
      (congrArg (fun z : I×V => z.2) hp)
  have hc : Nat.card (OtherCopies i×V)≤Nat.card S :=
    Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α:=OtherCopies i×V),
    Fintype.card_prod,otherCopies_card,Nat.card_coe_set_eq] at hc
  exact hc

end DoubleCritical.ProductIsolation
