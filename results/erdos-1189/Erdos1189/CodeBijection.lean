module
public import Mathlib.Data.Fintype.EquivFin
public import Erdos1189.CodeRestriction

@[expose] public section
namespace Erdos1189

/-- The finite pigeonhole part of the manuscript's codeword alternative.
The eligible codewords and primes may be arbitrary finite types (in the
application actual surviving words, and actual primes in one bin). -/
theorem restriction_bijection_or_empty {W Q:Type*} [Fintype W] [Fintype Q]
    (r : W → Q → Prop) (hcard:Fintype.card Q≤Fintype.card W)
    (huniq : ∀ w w' q, r w q → r w' q → w = w') :
    (∃ w,∀ q,¬r w q) ∨
      ∃ e:W≃Q,∀ w q,r w q↔e w=q := by
  classical
  by_cases h:∃ w,∀ q,¬r w q
  · exact Or.inl h
  · have hall:∀ w,∃ q,r w q:=by
      intro w
      by_contra hn
      exact h ⟨w,fun q hq=>hn ⟨q,hq⟩⟩
    choose f hf using hall
    have hi:Function.Injective f:=by
      intro w w' he
      have hr : r w' (f w) := by rw [he]; exact hf w'
      exact huniq w w' (f w) (hf w) hr
    have hc:Fintype.card W=Fintype.card Q:=
      le_antisymm (Fintype.card_le_of_injective f hi) hcard
    have hb:Function.Bijective f:=(Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩
    let e:W≃Q:=Equiv.ofBijective f hb
    refine Or.inr ⟨e,?_⟩
    intro w q
    change r w q↔f w=q
    constructor
    · intro hr
      obtain ⟨w',hw'⟩:=hb.2 q
      have hr':r w' q:=hw' ▸ hf w'
      have he:=huniq w w' q hr hr'
      rw [he]
      exact hw'
    · intro he
      exact he ▸ hf w

end Erdos1189
