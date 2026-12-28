module

public import DoubleCritical.CoverageMarkingFibers

/-! # Exact conditioning factor (s+1)^(MP) in (12).
The full product of count events is the rectangle of one-coordinate
exact count events. Using the integer mode estimate and the two equal
fiber identities gives the conditioning transfer by literal multiplication.
No division by a possibly zero weight, probability axioms, or conditioning
on successful earlier bad events is used. -/

@[expose] public section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
noncomputable section
variable {B J : Type*} [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
variable (S : J→Finset B)

noncomputable def permFixedEvent (T : Finset (∀ j,FixedMasks (S j))) : Finset (J→Equiv.Perm B) := by
  classical
  exact Finset.univ.filter (fun σ=>fixedMaskFamily S σ∈T)

theorem perm_fixed_count (T : Finset (∀ j,FixedMasks (S j))) :
    (permFixedEvent S T).card=T.card*(∏ j,maskFiberCount (S j)) := mask_family_event_count S T

theorem full_perm_fixed_count :
    Fintype.card (J→Equiv.Perm B)=Fintype.card (∀ j,FixedMasks (S j))*(∏ j,maskFiberCount (S j)) := by
  classical
  simpa [permFixedEvent] using perm_fixed_count S (Finset.univ : Finset (∀ j,FixedMasks (S j)))

theorem full_draw_fixed_rectangle :
    drawFixedEvent S (Finset.univ : Finset (∀ j,FixedMasks (S j)))=
      rectangle (fun j=>exactDrawCount (S j)) := by
  classical
  ext f
  simp only [drawFixedEvent,Finset.mem_filter,Finset.mem_univ,true_and,rectangle,Fintype.mem_piFinset]
  constructor
  · intro hf j
    obtain ⟨t,_,ht⟩ := Finset.mem_map.mp hf
    have he : drawMask (S j) (f j)=(t j).val := (congrFun ht j).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he,(t j).property]⟩
  · intro hf
    let t : ∀ j,FixedMasks (S j) := fun j=>⟨drawMask (S j) (f j),(Finset.mem_filter.mp (hf j)).2⟩
    exact Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩

theorem full_draw_conditioning_bound :
    Fintype.card (J→B→B)≤(Fintype.card B+1)^(Fintype.card J)*
      (drawFixedEvent S (Finset.univ : Finset (∀ j,FixedMasks (S j)))).card := by
  classical
  rw [full_draw_fixed_rectangle S]
  simp only [rectangle,Fintype.card_piFinset,Fintype.card_fun]
  have hb : (∏ _j : J,Fintype.card (B→B))≤
      ∏ j : J,(Fintype.card B+1)*(exactDrawCount (S j)).card :=
    Finset.prod_le_prod (fun j _=>exact_draw_count_fraction (S j))
  rw [Finset.prod_mul_distrib] at hb
  simpa using hb

/-- Transfer any actual event on the fixed masks from the uniform full
permutation experiment to independent marking, with the exact factor
from (12). The right event already imposes the count conditions, and
may later be enlarged to its unrestricted draw event. -/
theorem conditioning_transfer (T : Finset (∀ j,FixedMasks (S j))) :
    (permFixedEvent S T).card*Fintype.card (J→B→B) ≤
      Fintype.card (J→Equiv.Perm B)*(Fintype.card B+1)^(Fintype.card J)*(drawFixedEvent S T).card := by
  classical
  have hb:=full_draw_conditioning_bound S
  rw [draw_fixed_event_count S (Finset.univ : Finset (∀ j,FixedMasks (S j))),Finset.card_univ] at hb
  rw [perm_fixed_count S T,full_perm_fixed_count S,draw_fixed_event_count S T]
  calc
    _ ≤ (T.card*(∏ j,maskFiberCount (S j)))*
        ((Fintype.card B+1)^(Fintype.card J)*(Fintype.card (∀ j,FixedMasks (S j))*drawWeight S)) :=
      Nat.mul_le_mul_left _ hb
    _ = _ := by ac_rfl

end
end DoubleCritical.FiniteExposure
