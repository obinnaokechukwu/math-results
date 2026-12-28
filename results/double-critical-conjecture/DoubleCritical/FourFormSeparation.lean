module

public import DoubleCritical.SpecialForms

/-! # Four distinguishing forms (§5.1)
The support of a difference word supplies differing coordinate forms. If
it has size at most three, the two boundary cycle edges distinguish two
adjacent-sum forms. If the support is a singleton, the total sum differs
as well. All these form tags are distinct. -/

@[expose] public section

open scoped BigOperators
namespace DoubleCritical.SpecialForms

universe u
variable {E : Type u} [Field E] [DecidableEq E]

omit [DecidableEq E] in
theorem value_support_sum {d : ℕ} (f : Form d) (x : LinearLevels.Word d E) :
    value f x = ∑ i∈support f, x i := by
  unfold value LinearLevels.eval coefficient
  calc
    _ = ∑ i, if i∈support f then x i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈support f <;> simp [hi]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp

omit [DecidableEq E] in
theorem value_coordinate {d : ℕ} (i : Fin d) (x : LinearLevels.Word d E) :
    value (Sum.inl i) x=x i := by
  rw [value_support_sum];simp [support]

omit [DecidableEq E] in
theorem value_adjacent {d : ℕ} (hd : 4≤d) (i : Fin d) (x : LinearLevels.Word d E) :
    value (Sum.inr (Sum.inl i)) x=x i+x (finRotate d i) := by
  rw [value_support_sum]
  change (∑ j∈({i,finRotate d i}:Finset (Fin d)), x j)=x i+x (finRotate d i)
  exact Finset.sum_pair (f:=x) (fun h => rotate_ne_self (by omega) i h.symm)

omit [DecidableEq E] in
theorem value_total {d : ℕ} (x : LinearLevels.Word d E) :
    value (Sum.inr (Sum.inr ())) x=∑ i,x i := by
  exact value_support_sum (Sum.inr (Sum.inr ())) x

def differenceSupport {d : ℕ} (x y : LinearLevels.Word d E) : Finset (Fin d) :=
  Finset.univ.filter (fun i => x i≠y i)

noncomputable def distinguishingForms {d : ℕ} (x y : LinearLevels.Word d E) : Finset (Form d) :=
  Finset.univ.filter (fun f => value f x≠value f y)

theorem coordinate_image_subset {d : ℕ} (x y : LinearLevels.Word d E) :
    (differenceSupport x y).image Sum.inl ⊆ distinguishingForms x y := by
  intro f hf
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [value_coordinate] using (Finset.mem_filter.mp hi).2⟩

omit [DecidableEq E] in
theorem boundary_different {d : ℕ} (hd : 4≤d) (x y : LinearLevels.Word d E) (i : Fin d)
    (h : (x i=y i ∧ x (finRotate d i)≠y (finRotate d i)) ∨
      (x i≠y i ∧ x (finRotate d i)=y (finRotate d i))) :
    value (Sum.inr (Sum.inl i)) x≠value (Sum.inr (Sum.inl i)) y := by
  rw [value_adjacent hd,value_adjacent hd]
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · intro he
    rw [h1] at he
    exact h2 (add_left_cancel he)
  · intro he
    rw [h2] at he
    exact h1 (add_right_cancel he)

theorem total_different_singleton {d : ℕ} (x y : LinearLevels.Word d E) (i : Fin d)
    (h : differenceSupport x y={i}) : value (Sum.inr (Sum.inr ())) x≠value (Sum.inr (Sum.inr ())) y := by
  have hmem : i∈differenceSupport x y := by
    rw [h]
    exact Finset.mem_singleton_self i
  have hi : x i≠y i := (Finset.mem_filter.mp hmem).2
  intro he
  rw [value_total,value_total] at he
  have hz : (∑ j, (x j-y j))=0 := by rw [Finset.sum_sub_distrib,he,sub_self]
  have hsingle : (∑ j, (x j-y j))=x i-y i := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      have hnot : j∉differenceSupport x y := by
        rw [h]
        intro hj
        exact hji (Finset.mem_singleton.mp hj)
      have hEq : x j=y j := by
        by_contra hn
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      rw [hEq,sub_self]
    · simp
  exact hi (sub_eq_zero.mp (hsingle.symm.trans hz))

theorem four_forms {d : ℕ} (hd : 4≤d) (x y : LinearLevels.Word d E) (hne : x≠y) :
    4≤(distinguishingForms x y).card := by
  classical
  let _ : NeZero d := ⟨by omega⟩
  let S := differenceSupport x y
  let F := distinguishingForms x y
  let C : Finset (Form d) := S.image Sum.inl
  have hC : C.card = S.card := Finset.card_image_of_injective _ (fun _ _ he => Sum.inl.inj he)
  have hCF : C⊆F := coordinate_image_subset x y
  have hs : S.Nonempty := by
    by_contra hn
    apply hne
    funext i
    by_contra hi
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  by_cases hlarge : 4≤S.card
  · exact hlarge.trans (hC ▸ Finset.card_le_card hCF)
  · have hproper : S.card<d := by omega
    have h0 : ∃ i, x i=y i := by
      by_contra hn
      have hU : S=Finset.univ := by
        ext i
        constructor
        · intro _
          exact Finset.mem_univ i
        · intro hi
          exact Finset.mem_filter.mpr ⟨hi,fun he => hn ⟨i,he⟩⟩
      rw [hU,Finset.card_univ,Fintype.card_fin] at hproper
      omega
    obtain ⟨i,hi⟩ := hs
    have h1 : ∃ i, x i≠y i := ⟨i,(Finset.mem_filter.mp hi).2⟩
    let b : Fin d → Bool := fun i => decide (x i≠y i)
    have hb0 : ∃ i, b i=false := by obtain ⟨i,hi⟩ := h0; exact ⟨i,by simp [b,hi]⟩
    have hb1 : ∃ i, b i=true := by obtain ⟨i,hi⟩ := h1; exact ⟨i,by simp [b,hi]⟩
    obtain ⟨a,c,hac,ha,hc⟩ := CycleBoundary.exists_two_boundary_edges b hb0 hb1
    have ha' : value (Sum.inr (Sum.inl a)) x≠value (Sum.inr (Sum.inl a)) y :=
      boundary_different hd x y a (Or.inl ⟨by simpa [b] using ha.1,by simpa [b] using ha.2⟩)
    have hc' : value (Sum.inr (Sum.inl c)) x≠value (Sum.inr (Sum.inl c)) y :=
      boundary_different hd x y c (Or.inr ⟨by simpa [b] using hc.1,by simpa [b] using hc.2⟩)
    let A : Finset (Form d) := {Sum.inr (Sum.inl a),Sum.inr (Sum.inl c)}
    have hA : A.card=2 := Finset.card_pair (fun he => hac (Sum.inl.inj (Sum.inr.inj he)))
    have hAF : A⊆F := by
      intro f hf
      rcases Finset.mem_insert.mp hf with he | he
      · subst f
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha'⟩
      · have he' := Finset.mem_singleton.mp he
        subst f
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc'⟩
    have hdisj : Disjoint C A := by
      apply Finset.disjoint_left.mpr
      intro f hf hfa
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
      simp [A] at hfa
    have hsub : C∪A⊆F := Finset.union_subset hCF hAF
    have hcU : (C∪A).card=S.card+2 := by rw [Finset.card_union_of_disjoint hdisj,hC,hA]
    by_cases hs2 : 2≤S.card
    · change 4≤F.card
      calc
        4≤S.card+2 := by omega
        _ = (C∪A).card := hcU.symm
        _ ≤ F.card := Finset.card_le_card hsub
    · have hs1 : S.card=1 := by
        have hp : 0<S.card := Finset.card_pos.mpr ⟨i,hi⟩
        omega
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hs1
      let t : Form d := Sum.inr (Sum.inr ())
      have ht : t∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,total_different_singleton x y j hj⟩
      have hn : t∉C∪A := by
        intro he
        rcases Finset.mem_union.mp he with he | he
        · obtain ⟨l,_,hl⟩ := Finset.mem_image.mp he
          change (Sum.inl l : Form d) = Sum.inr (Sum.inr ()) at hl
          cases hl
        · simp [A,t] at he
      have hi : insert t (C∪A)⊆F := Finset.insert_subset_iff.mpr ⟨ht,hsub⟩
      have hcard := Finset.card_le_card hi
      rw [Finset.card_insert_of_notMem hn,hcU,hs1] at hcard
      exact hcard

end DoubleCritical.SpecialForms
