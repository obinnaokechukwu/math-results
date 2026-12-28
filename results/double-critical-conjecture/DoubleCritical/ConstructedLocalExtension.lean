module

public import DoubleCritical.ActualReportSystem
public import DoubleCritical.UniformBitBudget
public import DoubleCritical.LocalToCommonExtension

/-! §7 actual local extension on the common old base. The reporting
system is constructed from the literal Lemma 3.1 source theorem,
not an input. The only local mathematical premises are the exact
request conditions and the existing bit property of the old factor.
The finite width inequality is supplied uniformly, not by counting
the entire R-dependent target family. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

open scoped BigOperators
variable {I O V L : Type*} [Fintype I] [DecidableEq I]
variable [Fintype O] [Fintype V] [Fintype L]

theorem constructed_local_extension
    (F : SimpleGraph V) (β : V→Bool) (hbit : BitProperty F β)
    (i : I) (X : Set V) (B : O→Finset L) (Q : L→Set V)
    (hReq : RequestConditions F X B Q)
    (hwidth : ∀ (j : ℕ) (width : Fin (Fintype.card O)→ℕ),
      2^j<12*Fintype.card L*(Fintype.card O+3) →
      (∀ g,width g≤96*j) → (∑ g,width g)+1≤Fintype.card I) :
    ∃ (A : Type) (_ : Fintype A) (N : A→Set (I×V)),
      IsExtension (copyJoin F) N ∧
      chi (deleteVertices (extensionGraph (copyJoin F) N)
        (joinVertexSet ((fun x=>(i,x)) '' X) ∅)) =
      chi (deleteVertices (copyJoin F) ((fun x=>(i,x)) '' X)) := by
  classical
  have hH : ∀ x : PEmpty.{1},chi (deleteVertices (⊥ : SimpleGraph PEmpty.{1}) {x})+1=
      chi (⊥ : SimpleGraph PEmpty.{1}) := fun x=>x.elim
  obtain ⟨ell,j,width,S,_,_,_,hj,hw,hProp⟩ :=
    proposition41_constructed F F (⊥ : SimpleGraph PEmpty.{1}) β hbit.1 hbit hH X B Q hReq
  have hfit := hwidth j width hj hw
  obtain ⟨hExt,hcost⟩ := hProp (surplusSlots (I:=I) width)
  obtain ⟨N,hN,hNC⟩ :=
    localToCommonExtension F i S (padAllowed Q) β X hfit hExt hcost
  exact ⟨ProductVertex S,Fintype.ofFinite _,N,hN,hNC⟩

theorem uniform_constructed_local_extension
    (F : SimpleGraph V) (β : V→Bool) (hbit : BitProperty F β)
    (i : I) (X : Set V) (B : O→Finset L) (Q : L→Set V)
    (hReq : RequestConditions F X B Q) (P h : ℕ)
    (hs : Fintype.card L≤requestLabelBound (Fintype.card V) h)
    (hb : Fintype.card O≤requestBlockBound P h)
    (hR : uniformCopyCount (Fintype.card V) P h≤Fintype.card I) :
    ∃ (A : Type) (_ : Fintype A) (N : A→Set (I×V)),
      IsExtension (copyJoin F) N ∧
      chi (deleteVertices (extensionGraph (copyJoin F) N)
        (joinVertexSet ((fun x=>(i,x)) '' X) ∅)) =
      chi (deleteVertices (copyJoin F) ((fun x=>(i,x)) '' X)) := by
  apply constructed_local_extension F β hbit i X B Q hReq
  intro j width hj hw
  exact (uniform_width_fits width hs hb hj hw).trans hR

theorem appendixA_constructed_local_extension
    (F : SimpleGraph V) (β : V→Bool) (hbit : BitProperty F β)
    (i : I) (X : Set V) (B : O→Finset L) (Q : L→Set V)
    (hReq : RequestConditions F X B Q)
    (hs : Fintype.card L≤ExplicitConstants.n96+3)
    (hb : Fintype.card O≤4*ExplicitConstants.P96+12)
    (hR : ExplicitConstants.R96≤Fintype.card I) :
    ∃ (A : Type) (_ : Fintype A) (N : A→Set (I×V)),
      IsExtension (copyJoin F) N ∧
      chi (deleteVertices (extensionGraph (copyJoin F) N)
        (joinVertexSet ((fun x=>(i,x)) '' X) ∅)) =
      chi (deleteVertices (copyJoin F) ((fun x=>(i,x)) '' X)) := by
  apply constructed_local_extension F β hbit i X B Q hReq
  intro j width hj hw
  exact (appendixA_uniform_width_fits width hs hb hj hw).trans hR

end DoubleCritical.ProductIsolation
