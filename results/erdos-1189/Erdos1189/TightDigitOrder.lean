module
public import Erdos1189.PrimeDigitModel
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace Erdos1189

/-- Literal order of prime-power digits: increasing prime, then increasing
exponent within that prime. -/
def tightLexRoster (N : ℕ) : Finset (Lex (ℕ×ℕ)) :=
  (digitLocations N).map (toLex : (ℕ×ℕ) ≃ Lex (ℕ×ℕ)).toEmbedding

theorem tightLexRoster_card (N : ℕ) : (tightLexRoster N).card=(digitLocations N).card := by
  simp [tightLexRoster]

noncomputable def tightDigitOrder (N : ℕ) : Fin (digitLocations N).card→Digit N := fun j=>
  let x := (tightLexRoster N).orderEmbOfFin (tightLexRoster_card N) j
  ⟨ofLex x,by
    have hx := (tightLexRoster N).orderEmbOfFin_mem (tightLexRoster_card N) j
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
    have he' : y=ofLex x := congrArg ofLex he
    exact he' ▸ hy⟩

theorem tightDigitOrder_injective (N : ℕ) : Function.Injective (tightDigitOrder N) := by
  intro a b h
  apply ((tightLexRoster N).orderEmbOfFin (tightLexRoster_card N)).injective
  have he := congrArg (fun x:Digit N => toLex x.val) h
  exact he

theorem tightDigitOrder_surjective (N : ℕ) : Function.Surjective (tightDigitOrder N) := by
  intro i
  have hi : toLex i.val∈tightLexRoster N := Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩
  let j := ((tightLexRoster N).orderIsoOfFin (tightLexRoster_card N)).symm ⟨toLex i.val,hi⟩
  refine ⟨j,Subtype.ext ?_⟩
  have he := ((tightLexRoster N).orderIsoOfFin (tightLexRoster_card N)).apply_symm_apply ⟨toLex i.val,hi⟩
  exact congrArg (fun z:↥(tightLexRoster N)=>ofLex z.val) he

/-- An earlier prime, or an earlier exponent of the same prime, has an
earlier index in the actual ordered roster. -/
theorem tightDigitOrder_index_le (N : ℕ) (a b : Fin (digitLocations N).card)
    (h : digitAlphabet N (tightDigitOrder N a)<digitAlphabet N (tightDigitOrder N b) ∨
      digitAlphabet N (tightDigitOrder N a)=digitAlphabet N (tightDigitOrder N b) ∧
      digitLevel N (tightDigitOrder N a)≤digitLevel N (tightDigitOrder N b)) : a.val≤b.val := by
  have h' : toLex (tightDigitOrder N a).val≤toLex (tightDigitOrder N b).val :=
    Prod.Lex.toLex_le_toLex.mpr h
  change (tightLexRoster N).orderEmbOfFin (tightLexRoster_card N) a ≤
    (tightLexRoster N).orderEmbOfFin (tightLexRoster_card N) b at h'
  exact ((tightLexRoster N).orderEmbOfFin (tightLexRoster_card N)).le_iff_le.mp h'

end Erdos1189
