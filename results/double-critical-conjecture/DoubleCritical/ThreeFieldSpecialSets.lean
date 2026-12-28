module

public import DoubleCritical.GlobalSpecialSets
public import DoubleCritical.TraceLoss
public import DoubleCritical.TernaryFieldFoundation

/-! # Specialize the §5.1 construction to the actual ternary words. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

abbrev TernaryWord (d : ℕ) := LinearLevels.Word d (ZMod 3)
abbrev TernaryLevel (d : ℕ) := Level d (ZMod 3)

theorem unmarked_special_size (d : ℕ) (hd : 4≤d) (L : TernaryLevel d) :
    (levelFinset L).card=3^(d-1) := by rw [levelFinset_card hd,ternary_card]

theorem unmarked_special_intersection (d h : ℕ) (hd : 4≤d)
    (hbound : 3^(d-2)+3*h<3^(d-1)-h) {L J : TernaryLevel d} (hne : L≠J) :
    (levelFinset L∩levelFinset J).card<3^(d-1)-h := by
  have hc := levelFinset_inter_card_le hd hne
  rw [ternary_card] at hc
  omega

theorem ternary_marked_block {d h : ℕ} (hh : 3≤h)
    {K : Type*} [Fintype K] [DecidableEq K]
    (M : Finset (TernaryWord d)) (face : K → Finset (TernaryWord d))
    (hM : M.card≤h) (hface : ∀ k,face k⊆M)
    (hd : 10*h+Fintype.card K+10≤d) :
    Nonempty (MarkedBlockData (d:=d) M face (3^(d-1)) h) := by
  obtain ⟨hd₄,hreserve,hbudget,hgap,hsparse⟩ :=
    special_parameter_conditions h (Fintype.card K) d hh hd
  exact marked_block_exists face ternary_card hd₄ _ _ rfl hM hface (by omega) hbudget hgap hsparse

end DoubleCritical.SpecialForms
