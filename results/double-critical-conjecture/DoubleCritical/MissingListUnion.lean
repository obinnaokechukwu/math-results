module

public import DoubleCritical.MissingFullSample
public import DoubleCritical.FiniteSmallSets
public import DoubleCritical.AppendixAConstants

/-! # Union over all actual lists in §6.6.
For u missing names, the number of lists is at most
P·s^u·(1+Ps)^u. The fixed-list bound therefore gives (13), with
no loss for overlapping choices or any conditioning on other events.
The Appendix A finite-geometric estimate remains a separate lemma. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane FiniteExposure
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

local notation "P" => Phases (Block E m) d
local notation "B" => BinName (3^(d-1))

abbrev MissingList (Phase Name : Type*) := Phase × Finset Name × Finset (Phase×Name)

noncomputable def missingLists (u : ℕ) : Finset (MissingList P B) := by
  classical
  exact ((Finset.univ : Finset P) ×ˢ
    (((Finset.univ : Finset B).powersetCard u) ×ˢ smallSets (α:=P×B) u)).filter
      (fun t : MissingList P B =>∀ i∈t.2.2,i.1≠t.1)

omit [Field E] in
theorem missing_lists_card (u : ℕ) :
    (missingLists (E:=E) (m:=m) (d:=d) u).card≤
      Fintype.card P*(Fintype.card B)^u*(1+Fintype.card P*Fintype.card B)^u := by
  classical
  calc
    _ ≤ ((Finset.univ : Finset P) ×ˢ
      (((Finset.univ : Finset B).powersetCard u) ×ˢ smallSets (α:=P×B) u)).card := Finset.card_filter_le _ _
    _ = Fintype.card P*((Fintype.card B).choose u)*(smallSets (α:=P×B) u).card := by
      rw [Finset.card_product,Finset.card_product,Finset.card_powersetCard,
        Finset.card_univ,Finset.card_univ,Nat.mul_assoc]
    _ ≤ _ := by
      have hs : (smallSets (α:=P×B) u).card≤(1+Fintype.card P*Fintype.card B)^u := by
        simpa only [Fintype.card_prod] using (smallSets_card_le (α:=P×B) u)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)) hs

noncomputable def sizeMissingBad (u : ℕ) : Finset (PhaseSamples A) := by
  classical
  exact (missingLists (E:=E) (m:=m) (d:=d) u).biUnion
    (fun t : MissingList P B =>fixedMissingBad hc hroom A hd G hclique t.1 t.2.1 t.2.2)

theorem size_missing_ratio (u : ℕ) (hu : 4*u≤3^(d-1)) :
    (sizeMissingBad hc hroom A hd G hclique u).card*12^((q-200-h)*u) ≤
      (Fintype.card P*(Fintype.card B)^u*(1+Fintype.card P*Fintype.card B)^u)*
        Fintype.card (PhaseSamples A)*2^(q*u) := by
  classical
  have hU := union_ratio (missingLists (E:=E) (m:=m) (d:=d) u)
    (fun t : MissingList P B =>fixedMissingBad hc hroom A hd G hclique t.1 t.2.1 t.2.2)
    (12^((q-200-h)*u)) (2^(q*u)) (by
      intro t ht
      have hm : t∈((Finset.univ : Finset P) ×ˢ
          (((Finset.univ : Finset B).powersetCard u) ×ˢ smallSets (α:=P×B) u)) ∧
          (∀ i∈t.2.2,i.1≠t.1) := by
        simpa only [missingLists,Finset.mem_filter] using ht
      have hp := Finset.mem_product.mp hm.1
      have hL := Finset.mem_product.mp hp.2
      have hcard := (Finset.mem_powersetCard.mp hL.1).2
      have hsmall := (mem_smallSets _ _).mp hL.2
      rw [←hcard,Nat.mul_comm (Fintype.card (PhaseSamples A))]
      exact fixed_missing_ratio hc hroom A hd G hclique t.1 t.2.1 t.2.2
        hm.2 (by rwa [hcard]) (by rwa [hcard]))
  exact hU.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (missing_lists_card (E:=E) (m:=m) (d:=d) u)))

open scoped Classical in
theorem bad_missing_subset_sizes : badSets hc hroom A hd G hclique 4 ⊆
    (Finset.range (3^(d-1)/4)).biUnion
      (fun u=>sizeMissingBad hc hroom A hd G hclique (u+1)) := by
  classical
  intro ω hω
  have he : badMissing hc hroom A hd G hclique ω := by
    simpa only [badSets,badEvent,Finset.mem_filter,Finset.mem_univ,true_and] using hω
  obtain ⟨π,U,I,h₁,h₂,h₃,h₄,h₅⟩ := he
  let k := U.card-1
  have hk : k+1=U.card := by dsimp [k]; omega
  have hr : k<3^(d-1)/4 := by omega
  apply Finset.mem_biUnion.mpr
  refine ⟨k,Finset.mem_range.mpr hr,?_⟩
  rw [hk]
  simp only [sizeMissingBad,Finset.mem_biUnion]
  refine ⟨(π,U,I),?_,?_⟩
  · simp only [missingLists,Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,
        (mem_smallSets _ _).mpr h₃⟩⟩,h₄⟩
  · simpa only [fixedMissingBad,Finset.mem_filter,Finset.mem_univ,true_and] using h₅

end DoubleCritical.SpecialForms
