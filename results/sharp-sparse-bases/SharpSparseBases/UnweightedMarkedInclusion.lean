module
public import SharpSparseBases.UnweightedWitness
public import SharpSparseBases.CountingLower
import all SharpSparseBases.WitnessProbability

/-! # Exact marked endpoint inclusion law. -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {A : Type u} [Fintype A] [DecidableEq A]

abbrev MarkedSets (a : A) (k : ℕ) := {S : Finset A // S.card=k ∧ a∈S}

/-- The complement of the forced symbols parametrizes marked sets that
contain the forced endpoints. -/
noncomputable def markedContainEquiv (a : A) (F : Finset A) (k : ℕ) (hk : (insert a F).card≤k) :
    {S : MarkedSets a k // F⊆S.val} ≃
      {S // S∈((Finset.univ : Finset A) \ insert a F).powersetCard (k-(insert a F).card)} := by
  classical
  let D := insert a F
  refine
    { toFun := fun S => ⟨S.val.val \ D,?_⟩
      invFun := fun S => ⟨⟨S.val ∪ D,?_⟩,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hD : D⊆S.val.val := Finset.insert_subset_iff.mpr ⟨S.val.property.2,S.property⟩
    apply Finset.mem_powersetCard.mpr
    refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hx).2⟩,?_⟩
    rw [Finset.card_sdiff_of_subset hD,S.val.property.1]
  · obtain ⟨hs,hcard⟩ := Finset.mem_powersetCard.mp S.property
    have hd : Disjoint S.val D := Finset.disjoint_left.mpr (fun x hx hd => (Finset.mem_sdiff.mp (hs hx)).2 hd)
    refine ⟨?_,Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
    rw [Finset.card_union_of_disjoint hd,hcard]
    exact Nat.sub_add_cancel hk
  · exact (Finset.subset_insert _ _).trans Finset.subset_union_right
  · intro S
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.sdiff_union_of_subset (Finset.insert_subset_iff.mpr ⟨S.val.property.2,S.property⟩)
  · intro S
    apply Subtype.ext
    have hs := (Finset.mem_powersetCard.mp S.property).1
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h=>h.1.resolve_right h.2,fun h=>⟨Or.inl h,(Finset.mem_sdiff.mp (hs h)).2⟩⟩

/-- Uniform marked k-set endpoint inclusion, with exponent counting only
the distinct endpoints other than the distinguished symbol. -/
theorem markedContain_probability_le (a : A) (F : Finset A) {k : ℕ}
    (hk : 0<k) (hkr : k≤Fintype.card A) (hr : 2≤Fintype.card A) :
    uniformProb (fun S : MarkedSets a k => F⊆S.val) ≤
      (((k-1:ℕ):ℝ)/((Fintype.card A-1:ℕ):ℝ))^(F.erase a).card := by
  classical
  let r := Fintype.card A
  let j := (F.erase a).card
  have hD : (insert a F).card=j+1 := by
    have hh : insert a (F.erase a)=insert a F := by ext x; simp
    rw [←hh,Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
  rw [uniformProb_eq_card,markedSymbolSets_card a hk]
  by_cases hf : (insert a F).card≤k
  · have hj : j≤k-1 := by omega
    have he := Fintype.card_congr (markedContainEquiv a F k hf)
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hD] at he
    rw [he]
    have hcount := Nat.choose_mul (n:=r-1) (k:=k-1) (s:=j) hj
    have hn : 0<r-1 := by omega
    have hkj : k-1≤r-1 := Nat.sub_le_sub_right hkr 1
    have hjr : j≤r-1 := hj.trans hkj
    have h1 : 0<((r-1).choose (k-1):ℝ) := by exact_mod_cast Nat.choose_pos hkj
    have h2 : 0<((r-1).choose j:ℝ) := by exact_mod_cast Nat.choose_pos hjr
    have hC : (((r-1).choose (k-1):ℝ))*((k-1).choose j:ℝ)=
      (((r-1).choose j:ℝ))*(((r-1-j).choose (k-1-j):ℝ)) := by exact_mod_cast hcount
    have hEq : (r-(j+1)).choose (k-(j+1))=(r-1-j).choose (k-1-j) := by congr 1 <;> omega
    change ((r-(j+1)).choose (k-(j+1)):ℝ)/((r-1).choose (k-1):ℝ)≤_
    rw [hEq]
    calc
      _ = ((k-1).choose j:ℝ)/((r-1).choose j:ℝ) := by
        apply (div_eq_div_iff h1.ne' h2.ne').mpr
        nlinarith
      _ ≤ _ := choose_ratio_le_power hn hkj hjr
  · have hEmpty : IsEmpty {S : MarkedSets a k // F⊆S.val} := ⟨fun S => hf (by
      have he := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨S.val.property.2,S.property⟩)
      simpa [S.val.property.1] using he)⟩
    rw [Fintype.card_of_isEmpty,Nat.cast_zero,zero_div]
    positivity

end SharpSparseBases
