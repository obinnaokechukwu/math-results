module

public import DoubleCritical.MarkedProfilePullback
public import DoubleCritical.PhaseOuterGeometry
public import DoubleCritical.TraceLoss

/-! Exact original marked-index transport. The original face maximum
is recovered on every set from the finite recognition identities. -/

@[expose] public section
namespace DoubleCritical.PhaseData

open DoubleCritical.SpecialForms

universe u v w z l
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z} {α : Type l}
variable [DecidableEq V] [Fintype P] [Fintype α] [DecidableEq α]

theorem phase_original_mark_index
    (D : PhaseData V P B K) (faces : Finset (Finset α)) (G₀ : SimpleGraph α)
    (f : α↪V) (hmarks : D.marks=(Finset.univ : Finset α).map f)
    (hAdj : ∀ x y,D.graph.Adj (f x) (f y) ↔ G₀.Adj x y)
    (hrec : ∀ X : Finset α,D.recognitionCount (X.map f)=faceLoss faces X) :
    ∃ e : α↪D.marks,
      (∀ x y,G₀.Adj x y ↔ D.prescribedMarkedGraph.Adj (e x) (e y)) ∧
      (∀ Y : Set α,D.markedRecognition (e '' Y)=faceLoss faces Y.toFinite.toFinset) := by
  let e : α↪D.marks := (markedEquivOfFinsetImage D.marks f hmarks).toEmbedding
  have hval (x : α) : (e x).val=f x := markedEquivOfFinsetImage_val D.marks f hmarks x
  refine ⟨e,?_,?_⟩
  · intro x y
    have he := D.adj_marked_iff (e x).property (e y).property
    change G₀.Adj x y ↔ D.markedGraph.Adj (e x).val (e y).val
    rw [←he,hval x,hval y]
    exact (hAdj x y).symm
  · intro Y
    let Z : Finset α := Y.toFinite.toFinset
    have hZ : (Z:Set α)=Y := Y.toFinite.coe_toFinset
    have heSet : (fun y : D.marks => y.val) '' (e '' (Z:Set α))=(Z.map f:Set V) :=
      markedEquivOfFinsetImage_image D.marks f hmarks Z
    rw [hZ] at heSet
    have hT : D.markedTargetFinset (e '' Y)=Z.map f := by
      apply Finset.coe_injective
      rw [D.markedTargetFinset_coe]
      exact heSet
    unfold markedRecognition
    rw [hT]
    exact hrec Z

end DoubleCritical.PhaseData
