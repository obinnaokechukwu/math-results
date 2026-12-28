module

public import DoubleCritical.MarkedBlock
public import Mathlib.Data.Finset.Max

/-! # Exact trace maximum in §5.1, equation (7).
For a finite hereditary clique family containing all singletons, maximal
faces exist above every face. A trace family containing every maximal
face and consisting only of faces gives the manuscript's exact loss. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {I : Type v} [Fintype I] [DecidableEq I]

def maximalFace (C : Finset (Finset V)) (A : Finset V) : Prop :=
    A∈C ∧ ∀ B∈C,A⊆B → B=A

omit [Fintype V] in
theorem face_has_maximal (C : Finset (Finset V)) {A : Finset V} (hA : A∈C) :
    ∃ B, maximalFace C B ∧ A⊆B := by
  classical
  let U := C.filter (fun B => A⊆B)
  have hn : U.Nonempty := ⟨A,Finset.mem_filter.mpr ⟨hA,Finset.Subset.refl A⟩⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image U Finset.card hn
  have hB' := Finset.mem_filter.mp hB
  refine ⟨B,⟨hB'.1,?_⟩,hB'.2⟩
  intro D hD hBD
  have hDU : D∈U := Finset.mem_filter.mpr ⟨hD,hB'.2.trans hBD⟩
  exact (Finset.eq_of_subset_of_card_le hBD (hmax D hDU)).symm

noncomputable def faceLoss (C : Finset (Finset V)) (X : Finset V) : ℕ :=
    (C.filter (fun A => A⊆X)).sup Finset.card

noncomputable def traceLoss (T : I → Finset V) (X : Finset V) : ℕ :=
    Finset.univ.sup (fun i => (X∩T i).card)

omit [Fintype V] [DecidableEq I] in
theorem trace_loss_eq (C : Finset (Finset V)) (T : I → Finset V)
    (hhered : ∀ A∈C,∀ B, B⊆A → B∈C)
    (htrace : ∀ i,T i∈C)
    (hmax : ∀ A,maximalFace C A → ∃ i,T i=A)
    (X : Finset V) :
    traceLoss T X=faceLoss C X := by
  classical
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro i _
    have hA : X∩T i∈C := hhered (T i) (htrace i) _ Finset.inter_subset_right
    exact Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨hA,Finset.inter_subset_left⟩)
  · apply Finset.sup_le_iff.mpr
    intro A hA
    have ha := Finset.mem_filter.mp hA
    obtain ⟨B,hB,hAB⟩ := face_has_maximal C ha.1
    obtain ⟨i,hi⟩ := hmax B hB
    have hsub : A⊆X∩T i := fun x hx => Finset.mem_inter.mpr ⟨ha.2 hx,by rw [hi]; exact hAB hx⟩
    exact (Finset.card_le_card hsub).trans (Finset.le_sup (f:=fun j => (X∩T j).card) (Finset.mem_univ i))

omit [Fintype V] [DecidableEq I] in
/-- When X contains marks only, intersecting X with a full special set
is exactly the same as intersecting X with that phase's trace. -/
theorem full_special_trace_loss (M : Finset V) (S T : I → Finset V)
    (htrace : ∀ i,S i∩M=T i) (X : Finset V) (hX : X⊆M) :
    traceLoss S X=traceLoss T X := by
  classical
  unfold traceLoss
  congr 1
  funext i
  congr 1
  ext x
  rw [← htrace i]
  simp only [Finset.mem_inter]
  exact ⟨fun he=>⟨he.1,he.2,hX he.1⟩,fun he=>⟨he.1,he.2.1⟩⟩

end DoubleCritical.SpecialForms
