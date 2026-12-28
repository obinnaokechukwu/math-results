module

public import DoubleCritical.SlotFilling

/-! §7 assembly boundary: a product extension built for a selected factor
and its requests becomes an extension of the common R-fold join.
The exact target set goes to its designated copy. This bridge only
consumes the two substantive conclusions of Prop 4.1; it does not
introduce an additional assumption in the final headline. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

open scoped BigOperators

universe uE

variable {I V L : Type*} [Fintype I] [DecidableEq I] [Fintype V]

omit [Fintype V] in
theorem joinVertexSet_left_image {W : Type*} (X : Set V) :
    joinVertexSet X (∅ : Set W) = Sum.inl '' X := by
  ext z
  cases z with
  | inl x => simp [joinVertexSet]
  | inr y => simp [joinVertexSet]

theorem localToCommonExtension {b ell : ℕ} {width : Fin b→ℕ}
    (F : SimpleGraph V) (i : I) (S : ReportSystem L b ell width)
    (Q : L→Set V) (β : V→Bool) (X : Set V)
    (hwidth : (∑ g,width g)+1≤Fintype.card I)
    (hExt : IsExtension
      (productBase width (surplusSlots (I:=I) width) F F (⊥ : SimpleGraph PEmpty.{uE+1}))
      (productNeighbors (E:=PEmpty.{uE+1}) S Q β (surplusSlots (I:=I) width)))
    (hcost : chi (deleteVertices
      (realizedGraph S Q β (surplusSlots (I:=I) width) F F (⊥ : SimpleGraph PEmpty.{uE+1}))
      (joinVertexSet (joinVertexSet X ∅) ∅)) =
      chi (deleteVertices
        (productBase width (surplusSlots (I:=I) width) F F (⊥ : SimpleGraph PEmpty.{uE+1}))
        (joinVertexSet X ∅))) :
    ∃ N : ProductVertex S → Set (I×V),
      IsExtension (copyJoin F) N ∧
      chi (deleteVertices (extensionGraph (copyJoin F) N)
        (joinVertexSet ((fun x=>(i,x)) '' X) ∅)) =
      chi (deleteVertices (copyJoin F) ((fun x=>(i,x)) '' X)) := by
  classical
  let e : productBase width (surplusSlots (I:=I) width) F F
      (⊥ : SimpleGraph PEmpty.{uE+1}) ≃g copyJoin (I:=I) F :=
    productBaseIso F i (fillSlotsEquiv width i hwidth)
  let N := productNeighbors (E:=PEmpty.{uE+1}) S Q β (surplusSlots (I:=I) width)
  refine ⟨transportNeighborhood e N,isExtension_transport e N hExt,?_⟩
  have he := target_cost_transport e N (joinVertexSet X ∅) hcost
  have ht : e '' joinVertexSet X ∅ = (fun x=>(i,x)) '' X := by
    rw [joinVertexSet_left_image]
    exact productBaseIso_target_image F i (fillSlotsEquiv width i hwidth) X
  rw [ht] at he
  exact he

end DoubleCritical.ProductIsolation
