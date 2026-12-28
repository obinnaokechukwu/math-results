module

public import DoubleCritical.TihanyLossSplit
public import DoubleCritical.Optimal
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-! Section 8.3: complete optimal-coloring characterization of a split.
The color indices of an optimal coloring are all nonempty classes.
The extrema below are attained on actual optimal colorings. -/

@[expose] public section
namespace DoubleCritical

universe u
variable {V : Type u}

/-- Every indexed class of an optimal coloring is nonempty, so a choice
of j distinct indices is a choice of j distinct whole classes. -/
theorem split_optimal_class_nonempty (G : SimpleGraph V) [Finite V]
    (C : G.Coloring (Fin (chi G))) (c : Fin (chi G)) :
    ({x : V | C x=c} : Set V).Nonempty := optimal_surjective G C c

/-- Color classes of an optimum that meet X. -/
noncomputable def splitTouched {G : SimpleGraph V}
    (C : G.Coloring (Fin (chi G))) (X : Set V) : Finset (Fin (chi G)) := by
  classical
  exact Finset.univ.filter (fun c => ∃ x ∈ X, C x = c)

theorem mem_splitTouched {G : SimpleGraph V}
    (C : G.Coloring (Fin (chi G))) (X : Set V) (c : Fin (chi G)) :
    c ∈ splitTouched C X ↔ ∃ x ∈ X, C x = c := by
  classical
  simp only [splitTouched,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Whole classes contained in X are exactly the colors not touching the
complement. There are no unused colors by optimal_surjective. -/
noncomputable def splitWhole {G : SimpleGraph V}
    (C : G.Coloring (Fin (chi G))) (X : Set V) : Finset (Fin (chi G)) :=
  Finset.univ \ splitTouched C Xᶜ

theorem mem_splitWhole {G : SimpleGraph V}
    (C : G.Coloring (Fin (chi G))) (X : Set V) (c : Fin (chi G)) :
    c ∈ splitWhole C X ↔ ∀ x : V, C x = c → x ∈ X := by
  classical
  simp only [splitWhole,Finset.mem_sdiff,Finset.mem_univ,true_and,mem_splitTouched]
  constructor
  · intro h x hc
    by_contra hx
    exact h ⟨x,hx,hc⟩
  · intro h he
    obtain ⟨x,hx,hc⟩ := he
    exact hx (h x hc)

theorem splitWhole_card {G : SimpleGraph V}
    (C : G.Coloring (Fin (chi G))) (X : Set V) :
    (splitWhole C X).card = chi G - (splitTouched C Xᶜ).card := by
  rw [splitWhole,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin]

theorem split_touch_count_exists (G : SimpleGraph V) [Finite V] (X : Set V) :
    ∃ n : ℕ, ∃ C : G.Coloring (Fin (chi G)), (splitTouched C X).card = n := by
  obtain ⟨C⟩ := colorable_chi G
  exact ⟨_,C,rfl⟩

/-- The manuscript's minimum u(X), taken over all optimal colorings. -/
noncomputable def splitU (G : SimpleGraph V) [Finite V] (X : Set V) : ℕ := by
  classical
  exact Nat.find (split_touch_count_exists G X)

theorem splitU_attained (G : SimpleGraph V) [Finite V] (X : Set V) :
    ∃ C : G.Coloring (Fin (chi G)), (splitTouched C X).card = splitU G X := by
  classical
  exact Nat.find_spec (split_touch_count_exists G X)

theorem splitU_le_touched (G : SimpleGraph V) [Finite V] (X : Set V)
    (C : G.Coloring (Fin (chi G))) : splitU G X ≤ (splitTouched C X).card := by
  classical
  exact Nat.find_min' (split_touch_count_exists G X) ⟨C,rfl⟩

/-- The manuscript's maximum l(X); attainment and maximality below verify
that the expression by complements is exactly the stated maximum. -/
noncomputable def splitL (G : SimpleGraph V) [Finite V] (X : Set V) : ℕ :=
  chi G - splitU G Xᶜ

theorem splitL_attained (G : SimpleGraph V) [Finite V] (X : Set V) :
    ∃ C : G.Coloring (Fin (chi G)), (splitWhole C X).card = splitL G X := by
  obtain ⟨C,hC⟩ := splitU_attained G Xᶜ
  exact ⟨C,by rw [splitWhole_card,hC,splitL]⟩

theorem splitWhole_le_splitL (G : SimpleGraph V) [Finite V] (X : Set V)
    (C : G.Coloring (Fin (chi G))) : (splitWhole C X).card ≤ splitL G X := by
  have h := splitU_le_touched G Xᶜ C
  rw [splitWhole_card,splitL]
  omega

theorem chi_le_splitU (G : SimpleGraph V) [Finite V] (X : Set V) :
    chi (G.induce X) ≤ splitU G X := by
  obtain ⟨C,hC⟩ := splitU_attained G X
  let S := splitTouched C X
  let D : (G.induce X).Coloring S := SimpleGraph.Coloring.mk
    (fun x => ⟨C x.val,(mem_splitTouched C X _).mpr ⟨x.val,x.property,rfl⟩⟩)
    (fun h he => C.valid h (congrArg Subtype.val he))
  have h := chi_le_of_coloring (G.induce X) D
  simpa only [Fintype.card_coe,S,hC] using h

theorem splitL_le_chi (G : SimpleGraph V) [Finite V] (X : Set V) :
    splitL G X ≤ chi (G.induce X) := by
  have h := chi_partition_le G X
  change chi G ≤ chi (G.induce X) + chi (G.induce Xᶜ) at h
  have h' := chi_le_splitU G Xᶜ
  unfold splitL
  omega

/-- Exact union of the indexed whole classes in an optimum. -/
def splitClassUnion {G : SimpleGraph V} (C : G.Coloring (Fin (chi G)))
    (A : Finset (Fin (chi G))) : Set V := {x | C x ∈ A}

/-- Every union of j whole classes has induced chromatic number exactly j. -/
theorem split_class_union_chi (G : SimpleGraph V) [Finite V]
    (C : G.Coloring (Fin (chi G))) (A : Finset (Fin (chi G))) :
    chi (G.induce (splitClassUnion C A)) = A.card := by
  let Y := splitClassUnion C A
  let B : Finset (Fin (chi G)) := Finset.univ \ A
  let D : (G.induce Y).Coloring A := SimpleGraph.Coloring.mk
    (fun x => ⟨C x.val,x.property⟩) (fun h he => C.valid h (congrArg Subtype.val he))
  let E : (G.induce Yᶜ).Coloring B := SimpleGraph.Coloring.mk
    (fun x => ⟨C x.val,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,x.property⟩⟩)
    (fun h he => C.valid h (congrArg Subtype.val he))
  have hu : chi (G.induce Y) ≤ A.card := by
    simpa only [Fintype.card_coe] using chi_le_of_coloring (G.induce Y) D
  have hv : chi (G.induce Yᶜ) ≤ B.card := by
    simpa only [Fintype.card_coe] using chi_le_of_coloring (G.induce Yᶜ) E
  have hB : B.card = chi G - A.card := by
    change (Finset.univ \ A).card = chi G - A.card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have hA : A.card ≤ chi G := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ A)
  have hp := chi_partition_le G Y
  change chi G ≤ chi (G.induce Y) + chi (G.induce Yᶜ) at hp
  change chi (G.induce Y) = A.card
  omega

/-- Equivalence between meeting every union of b classes and at least a
classes touching X in every optimum, when a+b=k+1. -/
theorem splitU_iff_meets_class_unions (G : SimpleGraph V) [Finite V]
    (X : Set V) (a b : ℕ) (hab : a+b=chi G+1) :
    a ≤ splitU G X ↔
      ∀ (C : G.Coloring (Fin (chi G))) (B : Finset (Fin (chi G))),
        B.card=b → (X ∩ splitClassUnion C B).Nonempty := by
  classical
  constructor
  · intro h C B hB
    by_contra hn
    let Z : Finset (Fin (chi G)) := Finset.univ \ splitTouched C X
    have hsub : B ⊆ Z := by
      intro c hc
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro he
      obtain ⟨x,hx,hxc⟩ := (mem_splitTouched C X c).mp he
      apply hn
      refine ⟨x,hx,?_⟩
      change C x ∈ B
      rw [hxc]
      exact hc
    have hz : Z.card = chi G - (splitTouched C X).card := by
      change (Finset.univ \ splitTouched C X).card = chi G - (splitTouched C X).card
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have ht := splitU_le_touched G X C
    have hb := Finset.card_le_card hsub
    have htcap : (splitTouched C X).card ≤ chi G := by
      simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ (splitTouched C X))
    omega
  · intro h
    by_contra hn
    obtain ⟨C,hC⟩ := splitU_attained G X
    let Z : Finset (Fin (chi G)) := Finset.univ \ splitTouched C X
    have hz : Z.card = chi G - (splitTouched C X).card := by
      change (Finset.univ \ splitTouched C X).card = chi G - (splitTouched C X).card
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have hb : b ≤ Z.card := by omega
    obtain ⟨B,hBZ,hB⟩ := Finset.exists_subset_card_eq hb
    obtain ⟨x,hx,hxb⟩ := h C B hB
    have hm := Finset.mem_sdiff.mp (hBZ (show C x ∈ B from hxb))
    exact hm.2 ((mem_splitTouched C X (C x)).mpr ⟨x,hx,rfl⟩)

/-- A finite deletion chain crosses level a for the first time, with all
original marked vertices on the earlier side. -/
theorem split_first_crossing (G : SimpleGraph V) [Finite V]
    (X : Set V) (a : ℕ) (hX : chi (G.induce X) < a) (ha : a ≤ chi G) :
    ∃ Y : Set V, X ⊆ Y ∧ chi (G.induce Y) < a ∧
      ∃ z : V, z ∉ Y ∧ chi (G.induce (insert z Y))=a := by
  classical
  let _ := Fintype.ofFinite V
  have hf : ∀ S : Finset V, a ≤ chi (G.induce (X ∪ (S : Set V))) →
      ∃ Y : Set V, X ⊆ Y ∧ chi (G.induce Y) < a ∧
        ∃ z : V, z ∉ Y ∧ chi (G.induce (insert z Y))=a := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro h
      have he : X ∪ ((∅ : Finset V) : Set V)=X := by simp
      rw [he] at h
      omega
    | @insert z S _ ih =>
      intro h
      let Y : Set V := X ∪ (S : Set V)
      by_cases hy : a ≤ chi (G.induce Y)
      · exact ih hy
      · have he : X ∪ ((insert z S : Finset V) : Set V)=insert z Y := by
          ext x
          constructor
          · intro hx
            rcases hx with hx|hx
            · exact Set.mem_insert_iff.mpr (Or.inr (Or.inl hx))
            · rcases Finset.mem_insert.mp hx with hzx|hxS
              · exact Set.mem_insert_iff.mpr (Or.inl hzx)
              · exact Set.mem_insert_iff.mpr (Or.inr (Or.inr hxS))
          · intro hx
            rcases Set.mem_insert_iff.mp hx with hzx|hx
            · exact Or.inr (Finset.mem_insert.mpr (Or.inl hzx))
            · rcases hx with hx|hx
              · exact Or.inl hx
              · exact Or.inr (Finset.mem_insert.mpr (Or.inr hx))
        rw [he] at h
        have hi := chi_induce_insert_le G Y z
        have hz : chi (G.induce (insert z Y))=a := by omega
        have hzn : z ∉ Y := by
          intro hmem
          rw [Set.insert_eq_of_mem hmem] at hz
          omega
        exact ⟨Y,fun x hx => Or.inl hx,by omega,z,hzn,hz⟩
  have he : X ∪ ((Finset.univ : Finset V) : Set V)=Set.univ := by
    ext x
    simp
  apply hf Finset.univ
  rw [he,chi_congr (SimpleGraph.induceUnivIso G)]
  exact ha

/-- If the optimal sum palette for a partition uses exactly k colors,
the induced coloring is an optimum of G. Its colors touching a subset
of the first side are bounded by that side's chromatic number. -/
theorem split_partition_optimal_touch (G : SimpleGraph V) [Finite V]
    (X Y : Set V) (hXY : X ⊆ Y)
    (hchi : chi G = chi (G.induce Y)+chi (G.induce Yᶜ)) :
    splitU G X ≤ chi (G.induce Y) := by
  classical
  obtain ⟨CY⟩ := colorable_chi (G.induce Y)
  obtain ⟨CZ⟩ := colorable_chi (G.induce Yᶜ)
  let K := Fin (chi (G.induce Y)) ⊕ Fin (chi (G.induce Yᶜ))
  let col : V → K := fun x =>
    if h : x ∈ Y then Sum.inl (CY ⟨x,h⟩) else Sum.inr (CZ ⟨x,h⟩)
  let C : G.Coloring K := SimpleGraph.Coloring.mk col (by
    intro x y hadj he
    by_cases hx : x ∈ Y <;> by_cases hy : y ∈ Y
    · exact CY.valid (show (G.induce Y).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hadj)
        (Sum.inl.inj (by simpa only [col,dite_eq_left hx,dite_eq_left hy] using he))
    · simp [col,hx,hy] at he
    · simp [col,hx,hy] at he
    · exact CZ.valid (show (G.induce Yᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hadj)
        (Sum.inr.inj (by simpa only [col,dite_eq_right hx,dite_eq_right hy] using he)))
  let e : K ≃ Fin (chi G) := Fintype.equivFinOfCardEq
    (by simpa only [K,Fintype.card_sum,Fintype.card_fin] using hchi.symm)
  let E : G.Coloring (Fin (chi G)) := G.recolorOfEquiv e C
  let A : Finset (Fin (chi G)) := Finset.univ.image
    (fun c : Fin (chi (G.induce Y)) => e (Sum.inl c))
  have hs : splitTouched E X ⊆ A := by
    intro c hc
    obtain ⟨x,hx,hxc⟩ := (mem_splitTouched E X c).mp hc
    have hxy := hXY hx
    refine Finset.mem_image.mpr ⟨CY ⟨x,hxy⟩,Finset.mem_univ _,?_⟩
    change e (col x)=c at hxc
    simpa only [col,dite_eq_left hxy] using hxc
  have hA : A.card ≤ chi (G.induce Y) := by
    simpa only [A,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_image_le (s:=(Finset.univ : Finset (Fin (chi (G.induce Y)))))
        (f:=fun c => e (Sum.inl c)))
  exact (splitU_le_touched G X E).trans ((Finset.card_le_card hs).trans hA)

theorem split_exists_of_deficient_side (G : SimpleGraph V) [Finite V]
    (X : Set V) (a b : ℕ) (hb : 1 ≤ b) (hab : a+b=chi G+1)
    (hX : chi (G.induce X)<a) (hu : a≤splitU G X) :
    ∃ Z : Set V, a≤chi (G.induce Z) ∧ b≤chi (G.induce Zᶜ) := by
  have ha : a ≤ chi G := by omega
  obtain ⟨Y,hXY,hY,z,_hzn,hZ⟩ := split_first_crossing G X a hX ha
  let Z : Set V := insert z Y
  by_cases hcomp : b ≤ chi (G.induce Zᶜ)
  · have hz : a≤chi (G.induce Z) := by
      change a≤chi (G.induce (insert z Y))
      omega
    exact ⟨Z,hz,hcomp⟩
  · have hs : Yᶜ ⊆ insert z Zᶜ := by
      intro x hx
      by_cases h : x=z
      · exact Set.mem_insert_iff.mpr (Or.inl h)
      · refine Set.mem_insert_iff.mpr (Or.inr ?_)
        change x ∉ insert z Y
        intro hm
        rcases Set.mem_insert_iff.mp hm with hm|hm
        · exact h hm
        · exact hx hm
    have hc1 := chi_induce_mono G hs
    have hc2 := chi_induce_insert_le G Zᶜ z
    have hc : chi (G.induce Yᶜ) ≤ b := by omega
    have hp := chi_partition_le G Y
    change chi G ≤ chi (G.induce Y)+chi (G.induce Yᶜ) at hp
    have he : chi G=chi (G.induce Y)+chi (G.induce Yᶜ) := by omega
    have ht := split_partition_optimal_touch G X Y hXY he
    omega

/-- Complete equivalence of (1) and (2) in manuscript Theorem 8.3. -/
theorem split_iff_optimal_extrema (G : SimpleGraph V) [Finite V]
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a+b=chi G+1) :
    (∃ X : Set V, a≤chi (G.induce X) ∧ b≤chi (G.induce Xᶜ)) ↔
      ∃ X : Set V, splitL G X<a ∧ a≤splitU G X := by
  constructor
  · rintro ⟨X,hX,hY⟩
    have hu := chi_le_splitU G X
    have hv := chi_le_splitU G Xᶜ
    refine ⟨X,?_,by omega⟩
    unfold splitL
    omega
  · rintro ⟨X,hl,hu⟩
    have hv : b≤splitU G Xᶜ := by
      unfold splitL at hl
      omega
    by_cases hX : a≤chi (G.induce X)
    · by_cases hY : b≤chi (G.induce Xᶜ)
      · exact ⟨X,hX,hY⟩
      · obtain ⟨Z,hZ,hZc⟩ := split_exists_of_deficient_side G Xᶜ b a
          (by omega) (by omega) (by omega) hv
        exact ⟨Zᶜ,hZc,Eq.mpr (congrArg (fun S : Set V => b ≤ chi (G.induce S)) (show (Zᶜ : Set V)ᶜ = Z from compl_compl Z)) hZ⟩
    · exact split_exists_of_deficient_side G X a b (by omega) hab (by omega) hu

/-- Complete equivalence of (2) and (3): each union of b classes meets
X, and no union of a classes is contained in X, in every optimum. -/
theorem split_extrema_iff_class_unions (G : SimpleGraph V) [Finite V]
    (a b : ℕ) (ha : 2 ≤ a) (_hb : 2 ≤ b) (hab : a+b=chi G+1) :
    (∃ X : Set V, splitL G X<a ∧ a≤splitU G X) ↔
      ∃ X : Set V,
        (∀ (C : G.Coloring (Fin (chi G))) (B : Finset (Fin (chi G))),
          B.card=b → (X ∩ splitClassUnion C B).Nonempty) ∧
        (∀ (C : G.Coloring (Fin (chi G))) (A : Finset (Fin (chi G))),
          A.card=a → ¬ splitClassUnion C A ⊆ X) := by
  classical
  constructor
  · rintro ⟨X,hl,hu⟩
    have hv : b≤splitU G Xᶜ := by
      unfold splitL at hl
      omega
    refine ⟨X,(splitU_iff_meets_class_unions G X a b hab).mp hu,?_⟩
    intro C A hA hsub
    obtain ⟨x,hx,hxa⟩ := (splitU_iff_meets_class_unions G Xᶜ b a (by omega)).mp hv C A hA
    exact hx (hsub hxa)
  · rintro ⟨X,hmeet,hnocontain⟩
    have hu := (splitU_iff_meets_class_unions G X a b hab).mpr hmeet
    have hv : b≤splitU G Xᶜ := by
      apply (splitU_iff_meets_class_unions G Xᶜ b a (by omega)).mpr
      intro C A hA
      by_contra hn
      apply hnocontain C A hA
      intro x hx
      by_contra hnot
      exact hn ⟨x,hnot,hx⟩
    refine ⟨X,?_,hu⟩
    unfold splitL
    omega

/-- Manuscript Theorem 8.3, all three full existential formulations.
The graph is arbitrary finite, not assumed critical or double-critical. -/
theorem theorem83_optimal_class_split (G : SimpleGraph V) [Finite V]
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a+b=chi G+1) :
    ((∃ X : Set V, a≤chi (G.induce X) ∧ b≤chi (G.induce Xᶜ)) ↔
      ∃ X : Set V, splitL G X<a ∧ a≤splitU G X) ∧
    ((∃ X : Set V, splitL G X<a ∧ a≤splitU G X) ↔
      ∃ X : Set V,
        (∀ (C : G.Coloring (Fin (chi G))) (B : Finset (Fin (chi G))),
          B.card=b → (X ∩ splitClassUnion C B).Nonempty) ∧
        (∀ (C : G.Coloring (Fin (chi G))) (A : Finset (Fin (chi G))),
          A.card=a → ¬ splitClassUnion C A ⊆ X)) :=
  ⟨split_iff_optimal_extrema G a b ha hb hab,
    split_extrema_iff_class_unions G a b ha hb hab⟩

end DoubleCritical
