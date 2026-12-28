module

public import DoubleCritical.FourFormSeparation
public import DoubleCritical.TraceReservation
public import DoubleCritical.MarkedSeparation
public import DoubleCritical.AdjustmentFamily

/-! # Finite level families and their separation counts (§5.1). -/

@[expose] public section

namespace DoubleCritical.SpecialForms

universe u v
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {d : ℕ}

noncomputable def levelFinset (L : Level d E) : Finset (LinearLevels.Word d E) := by
  classical
  exact Finset.univ.filter (fun x => value L.1 x=L.2)

theorem mem_levelFinset (L : Level d E) (x : LinearLevels.Word d E) :
    x∈levelFinset L ↔ value L.1 x=L.2 := by
  classical
  simp [levelFinset]

theorem levelFinset_card (hd : 4≤d) (L : Level d E) :
    (levelFinset L).card=Fintype.card E^(d-1) := by
  classical
  rw [← Fintype.card_coe]
  let e : (levelFinset L) ≃ {x : LinearLevels.Word d E // value L.1 x=L.2} := {
    toFun := fun x => ⟨x.val,(mem_levelFinset L x.val).mp x.property⟩
    invFun := fun x => ⟨x.val,(mem_levelFinset L x.val).mpr x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (level_size hd L.1 L.2)

theorem levelFinset_inter_card_le (hd : 4≤d) {L J : Level d E} (hne : L≠J) :
    (levelFinset L∩levelFinset J).card≤Fintype.card E^(d-2) := by
  classical
  by_cases h : L.1=J.1
  · have hn : L.2≠J.2 := fun he => hne (Prod.ext h he)
    have hem : levelFinset L∩levelFinset J=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hL := (mem_levelFinset L x).mp (Finset.mem_inter.mp hx).1
      have hJ := (mem_levelFinset J x).mp (Finset.mem_inter.mp hx).2
      exact hn (hL.symm.trans (by simpa only [h] using hJ))
    simp [hem]
  · rw [← Fintype.card_coe]
    let e : {x : LinearLevels.Word d E // x ∈ levelFinset L ∩ levelFinset J} ≃
        {x : LinearLevels.Word d E // value L.1 x=L.2 ∧ value J.1 x=J.2} := {
      toFun := fun x => ⟨x.val,(fun ⟨a,b⟩ => ⟨(mem_levelFinset L _).mp a,(mem_levelFinset J _).mp b⟩)
        (Finset.mem_inter.mp x.property)⟩
      invFun := fun x => ⟨x.val,Finset.mem_inter.mpr ⟨(mem_levelFinset L _).mpr x.property.1,(mem_levelFinset J _).mpr x.property.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    exact level_intersection_le hd h L.2 J.2

omit [Field E] [DecidableEq E] in
theorem level_count :
    Fintype.card (Level d E)=(2*d+1)*Fintype.card E := by
  rw [Fintype.card_prod,form_count]

theorem word_membership_count (x : LinearLevels.Word d E) :
    (Finset.univ.filter (fun L : Level d E => x∈levelFinset L)).card=2*d+1 := by
  classical
  let f : Form d → Level d E := fun i => (i,value i x)
  have he : Finset.univ.filter (fun L : Level d E => x∈levelFinset L)=Finset.univ.image f := by
    ext L
    rw [Finset.mem_filter,Finset.mem_image]
    simp only [Finset.mem_univ,true_and,mem_levelFinset]
    constructor
    · intro h; exact ⟨L.1,Prod.ext rfl h⟩
    · rintro ⟨i,hi⟩
      have hiF : i=L.1 := congrArg Prod.fst hi
      have hiV : value i x=L.2 := congrArg Prod.snd hi
      simpa only [hiF] using hiV
  rw [he,Finset.card_image_of_injective _ (fun i j hi => congrArg Prod.fst hi),Finset.card_univ,form_count]

theorem ordered_word_separation (hd : 4≤d) {x y : LinearLevels.Word d E} (hne : x≠y) :
    4≤(Finset.univ.filter (fun L : Level d E => x∈levelFinset L ∧ y∉levelFinset L)).card := by
  classical
  let S := distinguishingForms x y
  let f : Form d → Level d E := fun i => (i,value i x)
  have hs := four_forms hd x y hne
  have hsub : S.image f⊆Finset.univ.filter (fun L : Level d E => x∈levelFinset L ∧ y∉levelFinset L) := by
    intro L hL
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hL
    have hdiff := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_levelFinset _ _).mpr rfl,
      fun he => hdiff ((mem_levelFinset _ _).mp he).symm⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun i j hi => congrArg Prod.fst hi)] at hcard
  exact hs.trans hcard

variable {K : Type v} [Fintype K] [DecidableEq K]
variable {M : Finset (LinearLevels.Word d E)} (r : Reservations M K d)

omit [Fintype K] [DecidableEq K] in
theorem mark_omitting_levels (x : M) (y : LinearLevels.Word d E) :
    2*(Fintype.card E-1)≤((markLevels (E:=E) r x).filter
      (fun L => y∉levelFinset L)).card := by
  classical
  let U := markLevels (E:=E) r x
  let W : Finset (Level d E) := Finset.univ.image (fun i : Fin 2 =>
    (r (Sum.inl (x,i)),value (r (Sum.inl (x,i))) y))
  have hw : W.card≤2 := by
    simpa only [W,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_image_le (s:=Finset.univ) (f:=fun i : Fin 2 => (r (Sum.inl (x,i)),value (r (Sum.inl (x,i))) y)))
  have hu : U.card=2*Fintype.card E := markLevels_card r x
  have hsub : U \ W ⊆ U.filter (fun L => y∉levelFinset L) := by
    intro L hL
    have hU := (Finset.mem_sdiff.mp hL).1
    have hn := (Finset.mem_sdiff.mp hL).2
    apply Finset.mem_filter.mpr
    refine ⟨hU,fun hy => hn ?_⟩
    obtain ⟨⟨i,a⟩,_,rfl⟩ := Finset.mem_image.mp hU
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext rfl ((mem_levelFinset _ _).mp hy)⟩
  have hcard := Finset.card_le_card_sdiff_add_card (s:=U) (t:=W)
  have hs := Finset.card_le_card hsub
  rw [hu] at hcard
  have hbound : 2*(Fintype.card E-1) ≤ (U \ W).card := by omega
  exact hbound.trans hs

end DoubleCritical.SpecialForms
