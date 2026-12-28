module

public import DoubleCritical.CopyJoinLoss
public import Mathlib.Data.Fintype.Powerset

/-! Section 7: the target list includes every loss-one edge and precisely
those subsets of the distinguished marks meeting the manuscript inequality.
Repeated ordered endpoint descriptions are harmless; the budget counts
the larger indexed list. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

def LossOneEdges {V : Type*} (J : SimpleGraph V) :=
  {a : V × V // J.Adj a.1 a.2 ∧ loss J {a.1,a.2}=1}

def MarkTargets {M : Type*} (H : SimpleGraph M) (r : Set M → ℕ) :=
  {X : Set M // r X < chi (H.induce X)}

/-- Every target carries its actual deleted vertex set. -/
abbrev OuterTargets {V M : Type*} (J : SimpleGraph V) (H : SimpleGraph M)
    (r : Set M → ℕ) :=
  LossOneEdges J ⊕ MarkTargets H r

def outerTargetSet {V M : Type*} {J : SimpleGraph V} {H : SimpleGraph M}
    (marks : M ↪ V) {r : Set M → ℕ} :
    OuterTargets J H r → Set V
  | Sum.inl e => {e.val.1,e.val.2}
  | Sum.inr m => marks '' m.val

theorem outerTargets_cover_edges {V M : Type*} {J : SimpleGraph V} {H : SimpleGraph M}
    (marks : M ↪ V) {r : Set M → ℕ}
    (x y : V) (ha : J.Adj x y) (hl : loss J {x,y}=1) :
    ∃ q : OuterTargets J H r, outerTargetSet marks q={x,y} :=
  ⟨Sum.inl ⟨(x,y),ha,hl⟩,rfl⟩

theorem outerTargets_cover_marks {V M : Type*} {J : SimpleGraph V} {H : SimpleGraph M}
    (marks : M ↪ V) {r : Set M → ℕ}
    (X : Set M) (hx : r X<chi (H.induce X)) :
    ∃ q : OuterTargets J H r, outerTargetSet marks q=marks '' X :=
  ⟨Sum.inr ⟨X,hx⟩,rfl⟩

noncomputable instance {V : Type*} [Finite V] (J : SimpleGraph V) :
    Fintype (LossOneEdges J) := by
  change Fintype {a : V × V // J.Adj a.1 a.2 ∧ loss J {a.1,a.2}=1}
  exact Fintype.ofFinite _

noncomputable instance {M : Type*} [Fintype M]
    (H : SimpleGraph M) (r : Set M → ℕ) :
    Fintype (MarkTargets H r) := by
  classical
  change Fintype {X : Set M // r X < chi (H.induce X)}
  exact Fintype.ofFinite _

theorem outerTargets_card_le {V M : Type*} [Fintype V] [Fintype M]
    (J : SimpleGraph V) (H : SimpleGraph M) (r : Set M→ℕ) :
    Fintype.card (OuterTargets J H r) ≤
      (Fintype.card V)^2 + 2^(Fintype.card M) := by
  classical
  have he : Fintype.card (LossOneEdges J) ≤ Fintype.card (V×V) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hm : Fintype.card (MarkTargets H r) ≤ Fintype.card (Set M) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [Fintype.card_prod,← pow_two] at he
  rw [Fintype.card_set] at hm
  rw [Fintype.card_sum]
  exact Nat.add_le_add he hm

theorem outer_loss_one_edge_same_factor {I W : Type*}
    [Fintype I] [Fintype W] {F : SimpleGraph W} (hF : VertexCritical F)
    (e : LossOneEdges (copyJoin (I:=I) F)) :
    ∃ i x y, e.val.1=(i,x) ∧ e.val.2=(i,y) ∧
      F.Adj x y ∧ loss F {x,y}=1 :=
  copyJoin_loss_one_targets F hF e.val.1 e.val.2 e.property.1 e.property.2

end DoubleCritical.ProductIsolation
