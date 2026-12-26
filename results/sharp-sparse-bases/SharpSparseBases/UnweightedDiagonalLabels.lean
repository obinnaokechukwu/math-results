module
public import SharpSparseBases.UnweightedDiagonalScalar
public import SharpSparseBases.UnweightedWitness
@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u
variable {A : Type u} [Fintype A] [DecidableEq A] {k : ℕ}

/-- Actual number of marked second symbol sets containing a fixed subset J:
dropping the marked-symbol condition only increases it. -/
theorem diagonal_marked_sets_count (a : A) (J : Finset A) (hJ:J.card≤k) :
    ((Finset.univ : Finset {V : Finset A // V.card=k ∧ a∈V}).filter fun V=>J⊆V.val).card ≤
      (Fintype.card A).choose (k-J.card) := by
  classical
  let S := (Finset.univ : Finset {V : Finset A // V.card=k ∧ a∈V}).filter fun V=>J⊆V.val
  let P := ((Finset.univ : Finset A).powersetCard k).filter (J⊆·)
  have hsub : S.image Subtype.val ⊆ P := by
    intro V hV
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hV
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,v.property.1⟩,(Finset.mem_filter.mp hv).2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  unfold P at hc
  rw [Finset.card_filter_powersetCard_subset J _ k (Finset.subset_univ J) hJ,Finset.card_univ] at hc
  exact hc.trans (Nat.choose_le_choose _ (Nat.sub_le ..))

/-- Sum over marked second sets and possible full shared labels. The two
binomial factors of the paper count the chosen retained labels and new labels. -/
theorem diagonal_label_sum (a : A) (U : Finset A) (hU:U.card=k) (ρ : ℝ) (hρ:0≤ρ) :
    (∑ V : {V : Finset A // V.card=k ∧ a∈V},
      ∑ J∈(U∩V.val).powerset,ρ^(k-J.card)) ≤ overlapSum (Fintype.card A) k ρ := by
  classical
  have h (V : {V : Finset A // V.card=k ∧ a∈V}) :
      (U∩V.val).powerset=U.powerset.filter (fun J=>J⊆V.val) := by
    ext J
    simp only [Finset.mem_powerset,Finset.mem_filter]
    exact ⟨fun h=>⟨h.trans Finset.inter_subset_left,h.trans Finset.inter_subset_right⟩,
      fun h=>Finset.subset_inter h.1 h.2⟩
  simp_rw [h,Finset.sum_filter]
  rw [Finset.sum_comm]
  have hinner (J : Finset A) (hJ:J∈U.powerset) :
      (∑ V : {V : Finset A // V.card=k ∧ a∈V},if J⊆V.val then ρ^(k-J.card) else 0) ≤
      ((Fintype.card A).choose (k-J.card):ℝ)*ρ^(k-J.card) := by
    have hj : J.card≤k := hU ▸ Finset.card_le_card (Finset.mem_powerset.mp hJ)
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast diagonal_marked_sets_count a J hj) (pow_nonneg hρ _)
  apply (Finset.sum_le_sum hinner).trans
  unfold overlapSum
  have hmap : ∀ J∈U.powerset,k-J.card∈Finset.range (k+1) := by
    intro J hJ; simp
  rw [←Finset.sum_fiberwise_of_maps_to hmap (fun J=>((Fintype.card A).choose (k-J.card):ℝ)*ρ^(k-J.card))]
  apply Finset.sum_le_sum
  intro j hj
  have hjk : j≤k := by simpa using hj
  have he : U.powerset.filter (fun J=>k-J.card=j)=U.powersetCard (k-j) := by
    ext J
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
    constructor
    · rintro ⟨hJ,he⟩
      have hcard := Finset.card_le_card hJ
      exact ⟨hJ,by omega⟩
    · rintro ⟨hJ,he⟩
      exact ⟨hJ,by omega⟩
  have hsum :
      (∑ J∈U.powerset.filter (fun J=>k-J.card=j),((Fintype.card A).choose (k-J.card):ℝ)*ρ^(k-J.card)) =
      ((U.powersetCard (k-j)).card:ℝ)*((Fintype.card A).choose j:ℝ)*ρ^j := by
    have he' : (∑ J∈U.powerset.filter (fun J=>k-J.card=j),((Fintype.card A).choose (k-J.card):ℝ)*ρ^(k-J.card)) =
        ∑ _J∈U.powerset.filter (fun J=>k-J.card=j),((Fintype.card A).choose j:ℝ)*ρ^j := by
      apply Finset.sum_congr rfl
      intro J hJ
      rw [(Finset.mem_filter.mp hJ).2]
    rw [he',he,Finset.sum_const,nsmul_eq_mul]
    ring
  rw [hsum,Finset.card_powersetCard,hU,Nat.choose_symm hjk]
end SharpSparseBases
