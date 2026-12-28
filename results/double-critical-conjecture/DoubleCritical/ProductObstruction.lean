module

public import DoubleCritical.ProductGraph

/-! Obstruction part of Proposition 4.1. Every global optimum of the
joined old graph induces local optima with literally the same color-class
equivalence relations; no color classes are assumed to be nonempty without
the finite range/optimality argument. The chosen active product blocks
every color of the joined graph. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

open DoubleCritical.PrivateCover

/-- Convert the actual used palette to Fin(chi G) when its exact size is
chi G. The relation records equality of every pair of colors. -/
theorem optimal_from_used_palette {V A : Type*} [Fintype V] [DecidableEq A]
    (G : SimpleGraph V) (C : G.Coloring A)
    (h : (Finset.univ.image C).card=chi G) :
    ∃ D : G.Coloring (Fin (chi G)), ∀ x y, D x=D y ↔ C x=C y := by
  classical
  let U := Finset.univ.image C
  let D : G.Coloring U := SimpleGraph.Coloring.mk
    (fun x => ⟨C x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩)
    (fun hadj he => C.valid hadj (congrArg Subtype.val he))
  let e : U ≃ Fin (chi G) := Fintype.equivFinOfCardEq (by simpa [U] using h)
  let E := G.recolorOfEquiv e D
  refine ⟨E,?_⟩
  intro x y
  change e (D x)=e (D y) ↔ C x=C y
  constructor
  · intro he
    exact congrArg Subtype.val (e.injective he)
  · intro he
    exact congrArg e (Subtype.ext he)

theorem optimal_join_restrict {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (C : (join G H).Coloring (Fin (chi (join G H)))) :
    (∃ D : G.Coloring (Fin (chi G)), ∀ x y, D x=D y ↔ C (Sum.inl x)=C (Sum.inl y)) ∧
    (∃ D : H.Coloring (Fin (chi H)), ∀ x y, D x=D y ↔ C (Sum.inr x)=C (Sum.inr y)) := by
  classical
  let A := Finset.univ.image (restrictJoinLeft C)
  let B := Finset.univ.image (restrictJoinRight C)
  have hA : chi G ≤ A.card := chi_le_used_palette G (restrictJoinLeft C)
  have hB : chi H ≤ B.card := chi_le_used_palette H (restrictJoinRight C)
  have hd : Disjoint A B := join_palettes_disjoint C
  have hu := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hd,Fintype.card_fin] at hu
  have hu' := hu.trans_eq (chi_join G H)
  have ha : A.card=chi G := by omega
  have hb : B.card=chi H := by omega
  exact ⟨optimal_from_used_palette G (restrictJoinLeft C) ha,
    optimal_from_used_palette H (restrictJoinRight C) hb⟩

theorem optimal_copy_restrict {I W : Type*} [Fintype I] [Fintype W]
    {P : SimpleGraph W}
    (C : (copyJoin (I:=I) P).Coloring (Fin (chi (copyJoin (I:=I) P)))) (i : I) :
    ∃ D : P.Coloring (Fin (chi P)), ∀ x y, D x=D y ↔ C (i,x)=C (i,y) := by
  exact optimal_from_used_palette P (copyRestrict C i) (optimal_copy_palette C i)

/-- Every optimum has a blocked new product vertex. Here S is built from
the actual enlarged report alphabets by reportSystemOfPrivateCover.
The theorem uses the exact original obstruction, not a weakened variant. -/
theorem realized_blocking {V W E L : Type*} [Fintype V] [Fintype W] [Fintype E]
    {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (hbl : b<ell)
    (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E)
    (hbit : BitProperty P β)
    (hobs : ∀ C : F.Coloring (Fin (chi F)), ∃ i : Fin b,
      ∀ l∈S.blocks i, ¬ Served C (Q l))
    (C : (productBase width extra F P H).Coloring
      (Fin (chi (productBase width extra F P H)))) :
    ∃ p : ProductVertex S, Blocked C (productNeighbors (E:=E) S Q β extra) p := by
  classical
  obtain ⟨⟨CF,hF⟩,⟨CR,hR⟩⟩ := optimal_join_restrict C
  obtain ⟨⟨CP,hP⟩,_⟩ := optimal_join_restrict CR
  have opt (g : Fin b) (k : Fin (width g)) :
      ∃ D : P.Coloring (Fin (chi P)), ∀ x y,
        D x=D y ↔ C (Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x))) =
          C (Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,y))) := by
    obtain ⟨D,hD⟩ := optimal_copy_restrict CP (Sum.inl ⟨g,k⟩)
    refine ⟨D,fun x y => (hD x y).trans ?_⟩
    exact (hP _ _).trans (hR _ _)
  choose D hD using opt
  have existsBit g k : ∃ i : Bool, Blocked (D g k) (bitNeighborhood β) i :=
    hbit.2.2.1 (D g k)
  choose w hw using existsBit
  obtain ⟨g,hg⟩ := hobs CF
  obtain ⟨p,hvalid,hactive,hlabel⟩ := active_labels_transversal S hbl w g
  let a : ProductVertex S := ⟨p,hvalid⟩
  refine ⟨a,?_⟩
  intro c
  obtain ⟨z,hz⟩ := optimal_surjective (productBase width extra F P H) C c
  rcases z with v|z
  · have hnot := hg (label S p) hlabel
    have hblocked : ∃ y : V, y∉Q (label S p) ∧ CF y=CF v := by
      by_contra hn
      apply hnot
      refine ⟨v,?_⟩
      intro y hy
      by_contra hbad
      exact hn ⟨y,hbad,hy⟩
    obtain ⟨y,hy,he⟩ := hblocked
    exact ⟨Sum.inl y,hy,((hF y v).mp he).trans hz⟩
  · rcases z with ⟨slot,x⟩|x
    · rcases slot with ⟨g,k⟩|r
      · obtain ⟨y,hy,he⟩ := hw g k (D g k x)
        exact ⟨Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,y)),
          active_bit_adjacent S Q β extra a w hactive g k y hy,
          ((hD g k y x).mp he).trans hz⟩
      · exact ⟨Sum.inr (Sum.inl (Sum.inr r,x)),True.intro,hz⟩
    · exact ⟨Sum.inr (Sum.inr x),True.intro,hz⟩

/-- Thus the realized graph costs precisely one additional color.
The stronger IsExtension conclusion also needs the endpoint-deletion
colorings and vertex-criticality (handled separately). -/
theorem realized_chi_extra {V W E L : Type*} [Fintype V] [Fintype W] [Fintype E]
    {b ell : ℕ} {width : Fin b→ℕ}
    (S : ReportSystem L b ell width) (hbl : b<ell)
    (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E)
    (hbit : BitProperty P β)
    (hobs : ∀ C : F.Coloring (Fin (chi F)), ∃ i : Fin b,
      ∀ l∈S.blocks i, ¬ Served C (Q l)) :
    chi (realizedGraph S Q β extra F P H) =
      chi (productBase width extra F P H)+1 := by
  apply extension_chi_eq_of_blocking
  exact realized_blocking S hbl Q β extra F P H hbit hobs

end DoubleCritical.ProductIsolation
