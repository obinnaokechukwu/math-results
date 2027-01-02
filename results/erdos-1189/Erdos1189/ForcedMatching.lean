module
public import Erdos1189.FiniteHall
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace Erdos1189

/-- Match the whole target roster back to source copies, prescribing one pair. -/
theorem finiteHall_forced {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (c : α) (b : β)
    (hc : c ∈ S) (hb : b ∈ T) (hcard : S.card = T.card)
    (rel : α → β → Prop) [DecidableRel rel] (hcb : rel c b)
    (h : ∀ A ⊆ S.erase c, A.card ≤ ((T.erase b).filter fun x => ∃ a ∈ A, rel a x).card) :
    ∃ f : T → α, Function.Injective f ∧ (∀ x, f x ∈ S ∧ rel (f x) x.val) ∧ f ⟨b,hb⟩ = c := by
  classical
  obtain ⟨g,hg,hr⟩ := finiteHall (S.erase c) (T.erase b) rel h
  have hcard' : Fintype.card ↥(S.erase c) = Fintype.card ↥(T.erase b) := by
    simp only [Fintype.card_coe,Finset.card_erase_of_mem hc,Finset.card_erase_of_mem hb,hcard]
  let e : ↥(S.erase c) ≃ ↥(T.erase b) := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hcard'⟩)
  let f : T → α := fun x => if hx : x.val = b then c else
    (e.symm ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩).val
  have hnot : ∀ x : T, x.val ≠ b → f x ≠ c := by
    intro x hx
    simp only [f,dite_eq_right hx]
    exact (Finset.mem_erase.mp (e.symm ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩).property).1
  refine ⟨f,?_,?_,?_⟩
  · intro x y heq
    by_cases hx : x.val = b <;> by_cases hy : y.val = b
    · exact Subtype.ext (hx.trans hy.symm)
    · exact False.elim (hnot y hy (heq.symm.trans (by simp [f,hx])))
    · exact False.elim (hnot x hx (heq.trans (by simp [f,hy])))
    · simp only [f,dite_eq_right hx,dite_eq_right hy] at heq
      exact Subtype.ext (congrArg (fun z : ↥(T.erase b) => z.val) (e.symm.injective (Subtype.ext heq)))
  · intro x
    by_cases hx : x.val = b
    · simp only [f,dite_eq_left hx,hx]
      exact ⟨hc,hcb⟩
    · let y : ↥(T.erase b) := ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩
      have hy : g (e.symm y) = y := e.apply_symm_apply y
      have hz := hr (e.symm y)
      rw [hy] at hz
      simp only [f,dite_eq_right hx]
      exact ⟨(Finset.mem_erase.mp (e.symm y).property).2,hz⟩
  · simp [f]

end Erdos1189
