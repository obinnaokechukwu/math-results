module

public import DoubleCriticalV2.Cube.TargetCellLayout

@[expose] public section
namespace DoubleCritical.V2

universe u v z

/-- The exact layout returned by the constructive proof also has the
original prescribed free-coordinate width in every target cell.
This additive companion keeps the original theorem unchanged. -/
theorem target_layout_exists_with_width {n : ℕ} {T : Type z} [Fintype T]
    {J : T→Type u} [∀ t,Fintype (J t)] {L : T→Type v}
    (B : ∀ t,J t→Finset (L t)) (targetBit : T→Option (Fin n)) (b s0 j : ℕ)
    (hJ : ∀ t,Fintype.card (J t)≤b)
    (hB : ∀ t g,(B t g).Nonempty) (hsize : ∀ t g,(B t g).card≤s0)
    (hcap : s0*(b+4)≤2^j)
    (hn : 2*(1+b*(6*j+2))≤n)
    (hcount : Fintype.card T<2^(n-2*(1+b*(6*j+2)))) :
    ∃ D : TargetLayout B targetBit, ∀ t, (D.directions t).card=1+b*(6*j+2) := by
  classical
  let r := 1+b*(6*j+2)
  obtain ⟨F,hprot,hF,⟨S⟩⟩ := indexed_target_cells_exists targetBit
    (r:=r) (by unfold r; omega) hn hcount
  have h (t : T) : Nonempty (PlacedSelector (B t) (S.reservedCell t)
      (protectedDirections (targetBit t))) :=
    placed_selector_exists S t (protectedDirections (targetBit t)) (hprot t)
      (protectedDirections_card_le (targetBit t)) (hF t) (B t) b s0 j
      (hJ t) (hB t) (hsize t) hcap rfl
  exact ⟨⟨F,hprot,S,fun t => Classical.choice (h t)⟩,hF⟩

end DoubleCritical.V2
