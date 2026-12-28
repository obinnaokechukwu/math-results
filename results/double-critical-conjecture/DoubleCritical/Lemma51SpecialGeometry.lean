module

public import DoubleCritical.Lemma51Parameters
public import DoubleCritical.Lemma51MarkEmbedding
public import DoubleCritical.GlobalPaletteAllocation
public import DoubleCritical.SpecialSetConstruction
import Lean.Elab.Tactic.Omega

/-! Exact deterministic special-set geometry for the two Lemma 5.1
constructor branches. The full actual probability and optimum results
are deliberately not used in this special-set selection. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth

universe u

/-- Arbitrary original marks are embedded into one genuine block at a
least sufficient general dimension. The original finite faces, including
the empty face and every singleton, are transported by the same embedding. -/
theorem lemma51_marked_special_geometry
    {α : Type u} [Fintype α] [DecidableEq α]
    (K : Finset (Finset α)) (hempty : ∅∈K)
    (hsingle : ∀ x : α, ({x} : Finset α)∈K) :
    ∃ d : ℕ,
      10*max 3 (Fintype.card α)+K.card+10≤d ∧
      GeneralNumericCertificate d (max 3 (Fintype.card α)) ∧
      (∀ e : ℕ, 10*max 3 (Fintype.card α)+K.card+10≤e →
        GeneralNumericCertificate e (max 3 (Fintype.card α)) → d≤e) ∧
      ∃ i : α ↪ TernaryWord d,
      ∃ b₀ : Block (Lemma51Field d) (MGeneral d),
      Nonempty (SpecialSetCertificate b₀
        ((Finset.univ : Finset α).map i)
        (K.map (markFaceEmbedding i)) (max 3 (Fintype.card α))) := by
  classical
  let h := max 3 (Fintype.card α)
  obtain ⟨d,hd,cert,hmin⟩ := lemma51_least_general_dimension h K.card
  have hh : Fintype.card α≤h := le_max_right _ _
  have hh3 : 3≤h := le_max_left _ _
  obtain ⟨i⟩ := lemma51_mark_embedding hh hd
  let b₀ : Block (Lemma51Field d) (MGeneral d) :=
    (⟨0,by unfold MGeneral; omega⟩,Sum.inl (0,0))
  have hM : ((Finset.univ : Finset α).map i).card≤h := by
    rw [Finset.card_map,Finset.card_univ]
    exact hh
  have hC : 10*h+(K.map (markFaceEmbedding i)).card+10≤d := by
    rw [mark_faces_card]
    exact hd
  obtain ⟨A⟩ := special_sets_exist b₀ ((Finset.univ : Finset α).map i)
    (K.map (markFaceEmbedding i)) h hh3 hM
    (mark_faces_inside i K) (mark_faces_empty i K hempty)
    (mark_faces_singleton i K hsingle) hC
  exact ⟨d,hd,cert,hmin,i,b₀,⟨A⟩⟩

/-- The independent unmarked dimension 96 branch, using empty marks and
the sole empty face. It does not require a general numerical certificate
at dimension 96. -/
theorem lemma51_unmarked_special_geometry96 :
    ∃ b₀ : Block (Lemma51Field 96) (MGeneral 96),
      Nonempty (SpecialSetCertificate b₀
        (∅ : Finset (TernaryWord 96))
        ({∅} : Finset (Finset (TernaryWord 96))) 3) := by
  classical
  let b₀ : Block (Lemma51Field 96) (MGeneral 96) :=
    (⟨0,by unfold MGeneral; decide⟩,Sum.inl (0,0))
  refine ⟨b₀,special_sets_exist b₀
    (∅ : Finset (TernaryWord 96))
    ({∅} : Finset (Finset (TernaryWord 96))) 3 (by decide)
    (by simp) ?_ (by simp) ?_ ?_⟩
  · intro A hA
    have he : A=∅ := Finset.mem_singleton.mp hA
    exact he.le
  · intro x hx
    exact (Finset.notMem_empty x hx).elim
  · rw [Finset.card_singleton]
    decide

end DoubleCritical.SpecialForms
