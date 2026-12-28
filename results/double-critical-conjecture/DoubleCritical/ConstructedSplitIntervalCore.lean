module

public import DoubleCritical.TihanyLossSplit
public import DoubleCritical.MarkedOuterLossCore
public import DoubleCritical.SlotFilling
import Mathlib.Basic.Finite.Sum
import Lean.Elab.Tactic.Omega

/-! Exact loss-two seed, cone and splitting transport for Corollary 8.2. -/
@[expose] public section
namespace DoubleCritical

open ProductIsolation

universe u v w z

theorem split82_induced_edge_exists {V : Type u} [Finite V] (G : SimpleGraph V)
    (C : Set V) (hC : 2≤chi (G.induce C)) :
    ∃ x y : V, x∈C ∧ y∈C ∧ G.Adj x y := by
  classical
  by_contra hn
  let E : (G.induce C).Coloring (Fin 1) :=
    SimpleGraph.Coloring.mk (fun _=>0) (by
      intro x y ha _
      exact hn ⟨x.val,y.val,x.property,y.property,ha⟩)
  have hle := chi_le_of_coloring (G.induce C) E
  rw [Fintype.card_fin] at hle
  omega

theorem split82_loss_two_le {V : Type u} [Finite V] (G : SimpleGraph V)
    (hDC : IsDoubleCritical G) (C : Set V) (hC : 2≤chi (G.induce C)) :
    2≤loss G C := by
  obtain ⟨x,y,hx,hy,ha⟩ := split82_induced_edge_exists G C hC
  have hm : chi (deleteVertices G C) ≤ chi (deleteVertices G {x,y}) := by
    apply chi_induce_mono
    intro t ht hpair
    rcases Set.mem_insert_iff.mp hpair with he|he
    · exact ht (by rw [he]; exact hx)
    · exact ht (by rw [Set.mem_singleton_iff.mp he]; exact hy)
  have hd := hDC.2 x y ha
  have hsum := loss_add_deleted_chi G C
  omega

theorem split82_no_endpoint {V : Type u} [Finite V] (G : SimpleGraph V)
    (hDC : IsDoubleCritical G) (C : Set V) (hC : 2≤chi (G.induce C)) :
    chi (G.induce Cᶜ)+2≤chi G := by
  have h := split82_loss_two_le G hDC C hC
  have he := loss_add_deleted_chi G C
  change loss G C+chi (G.induce Cᶜ)=chi G at he
  omega

/-- A three-color induced set of loss two, completely joined to a large
old-copy reservoir, in an actual double-critical graph. -/
def Split82Certificate {V : Type u} (G : SimpleGraph V) : Prop :=
  IsDoubleCritical G ∧ ∃ C B : Set V,
    chi (G.induce C)=3 ∧ loss G C=2 ∧ Disjoint C B ∧
    (∀ x∈C,∀ y∈B,G.Adj x y) ∧ chi G+1≤2*(3+chi (G.induce B))

theorem split82_copy_chi {I : Type u} {V : Type v} [Finite I] [Finite V]
    (J : SimpleGraph V) (i : I) (C : Set V) :
    chi ((copyJoin (I:=I) J).induce (copyVertexMark i '' C))=chi (J.induce C) := by
  exact (chi_congr (induceEmbeddingIso (G:=J) (J:=copyJoin (I:=I) J)
    (copyVertexMark i) (by
      intro x y
      change J.Adj x y ↔ i≠i ∨ J.Adj x y
      simp) C)).symm

theorem split82_old_delete_le {V : Type u} {A : Type v} [Finite V] [Finite A]
    (J : SimpleGraph V) (N : A→Set V) (C : Set V) :
    chi (deleteVertices J C) ≤
      chi (deleteVertices (extensionGraph J N) (joinVertexSet C (∅:Set A))) := by
  apply chi_le_of_hom
  exact ⟨fun x=>⟨Sum.inl x.val,x.property⟩,fun ha=>ha⟩

theorem split82_simultaneous_seed {V : Type u} {A : Type v}
    [Fintype V] [Finite A] (J : SimpleGraph V) (n : ℕ)
    (N : A→Set (Fin n×V)) (hn : 2≤n)
    (C : Set V) (hchiC : chi (J.induce C)=3) (hlossC : loss J C=1)
    (hDC : IsDoubleCritical (extensionGraph (copyJoin (I:=Fin n) J) N))
    (hchi : chi (extensionGraph (copyJoin (I:=Fin n) J) N)=n*chi J+1) :
    Split82Certificate (extensionGraph (copyJoin (I:=Fin n) J) N) := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let O := copyJoin (I:=Fin n) J
  let L := extensionGraph O N
  let X : Set (Fin n×V) := copyVertexMark i '' C
  let Z : Set ((Fin n×V)⊕A) := joinVertexSet X ∅
  let f : OtherCopies i×V → (Fin n×V)⊕A := fun t=>Sum.inl (t.1.val,t.2)
  let B : Set ((Fin n×V)⊕A) := Set.range f
  have hXchi : chi (O.induce X)=3 :=
    (split82_copy_chi J i C).trans hchiC
  have hXloss : loss O X=1 := (copyJoin_loss_set J i C).trans hlossC
  have hZchi : chi (L.induce Z)=3 :=
    (chi_congr (stableExtensionOldInduceIso O N X)).symm.trans hXchi
  have hle := split82_old_delete_le O N X
  have ho := loss_add_deleted_chi O X
  have hl := loss_add_deleted_chi L Z
  have hOchi : chi O=n*chi J := by rw [chi_copyJoin,Fintype.card_fin]
  have hLchi : chi L=n*chi J+1 := hchi
  have hZu : loss L Z≤2 := by
    change chi (deleteVertices O X)≤chi (deleteVertices L Z) at hle
    omega
  have hZl : 2≤loss L Z := split82_loss_two_le L hDC Z (by omega)
  have hdis : Disjoint Z B := by
    apply Set.disjoint_left.mpr
    rintro t ht ⟨v,rfl⟩
    change (v.1.val,v.2)∈X at ht
    obtain ⟨x,hx,he⟩ := ht
    have hf : i=v.1.val := congrArg Prod.fst he
    exact v.1.property hf.symm
  have hj : ∀ x∈Z,∀ y∈B,L.Adj x y := by
    rintro (x|a) hx y ⟨v,rfl⟩
    · change x∈X at hx
      obtain ⟨t,ht,rfl⟩ := hx
      exact Or.inl (fun he=>v.1.property he.symm)
    · exact False.elim hx
  have hB : (n-1)*chi J≤chi (L.induce B) := by
    let m : copyJoin (I:=OtherCopies i) J →g L.induce B :=
      ⟨fun t=>⟨f t,⟨t,rfl⟩⟩,by
        intro a b hab
        change a.1.val≠b.1.val ∨ J.Adj a.2 b.2
        rcases hab with h|h
        · exact Or.inl (fun he=>h (Subtype.ext he))
        · exact Or.inr h⟩
    have h := chi_le_of_hom m
    rw [chi_copyJoin,otherCopies_card,Fintype.card_fin] at h
    exact h
  have hmul := Nat.mul_le_mul_right (chi J) (show n≤2*(n-1) from by omega)
  rw [Nat.mul_assoc] at hmul
  have hZloss : loss L Z=2 := by omega
  have hbound : chi L+1≤2*(3+chi (L.induce B)) := by omega
  exact ⟨hDC,Z,B,hZchi,hZloss,hdis,hj,hbound⟩

def split82InduceJoinIso {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) (X : Set V) (Y : Set W) :
    (join G H).induce (joinVertexSet X Y) ≃g join (G.induce X) (H.induce Y) where
  toEquiv := @Equiv.subtypeSum V W (fun z=>z∈joinVertexSet X Y)
  map_rel_iff' := by
    rintro ⟨x|x,hx⟩ ⟨y|y,hy⟩ <;> rfl

theorem split82_induce_join_chi {V : Type u} {W : Type v} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (X : Set V) (Y : Set W) :
    chi ((join G H).induce (joinVertexSet X Y))=chi (G.induce X)+chi (H.induce Y) := by
  rw [chi_congr (split82InduceJoinIso G H X Y),chi_join]

theorem split82_cone_certificate {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : Split82Certificate G) : Split82Certificate (cone G : SimpleGraph (V⊕PUnit.{u+1})) := by
  obtain ⟨hDC,C,B,hC,hL,hdis,hj,hbound⟩ := h
  let _ : Nonempty V := hDC.1.nonempty
  let H : SimpleGraph (PUnit.{u+1}) := ⊥
  let C' := joinVertexSet C (∅ : Set (PUnit.{u+1}))
  let B' := joinVertexSet B (Set.univ : Set (PUnit.{u+1}))
  have hc : chi ((cone G).induce C')=3 := by
    change chi ((join G H).induce C')=3
    rw [split82_induce_join_chi G H C ∅,hC]
    have he : chi (H.induce (∅:Set (PUnit.{u+1})))=0 := by
      let _ : IsEmpty (∅:Set (PUnit.{u+1})) := ⟨fun x=>x.property⟩
      exact chi_empty _
    rw [he,Nat.add_zero]
  have hl : loss (cone G) C'=2 := by
    change loss (join G H) C'=2
    rw [loss_join G H C ∅,hL,loss,chi_delete_empty,Nat.sub_self,Nat.add_zero]
  have hd : Disjoint C' B' := by
    apply Set.disjoint_left.mpr
    rintro (x|a) hx hy
    · exact Set.disjoint_left.mp hdis hx hy
    · exact hx
  have hcross : ∀ x∈C',∀ y∈B',(cone G).Adj x y := by
    rintro (x|a) hx (y|b) hy
    · exact hj x hx y hy
    · exact join_adj_cross G H x b
    · exact False.elim hx
    · exact False.elim hx
  have hB : chi ((cone G).induce B')=chi (G.induce B)+1 := by
    change chi ((join G H).induce B')=chi (G.induce B)+1
    rw [split82_induce_join_chi G H B Set.univ,chi_congr H.induceUnivIso]
    have h1 : chi H=1 := by
      change chi (⊥ : SimpleGraph (PUnit.{u+1}))=1
      simp [chi,SimpleGraph.chromaticNumber_bot]
    rw [h1]
  refine ⟨(doubleCritical_cone_iff G).mpr hDC,C',B',hc,hl,hd,hcross,?_⟩
  rw [chi_cone,hB]
  omega

theorem split82_certificate_iff {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : Split82Certificate G) (a b : ℕ) (ha : 2≤a) (hb : 2≤b)
    (hab : a+b=chi G+1) :
    (∃ X : Set V,a≤chi (G.induce X) ∧ b≤chi (G.induce Xᶜ)) ↔
      (3≤a ∧ 3≤b) := by
  obtain ⟨hDC,C,B,hC,hL,hdis,hj,hbound⟩ := h
  constructor
  · rintro ⟨X,hxa,hxb⟩
    constructor
    · have h2 := split82_no_endpoint G hDC X (ha.trans hxa)
      omega
    · have h2 := split82_no_endpoint G hDC Xᶜ (hb.trans hxb)
      rw [compl_compl] at h2
      omega
  · rintro ⟨ha3,hb3⟩
    by_cases hle : a≤b
    · obtain ⟨X,hxa,hxb⟩ := lemma81_loss_join_split G C B hdis hj
        (by omega) a (by omega) (by omega)
      exact ⟨X,hxa,by omega⟩
    · obtain ⟨X,hxb,hxa⟩ := lemma81_loss_join_split G C B hdis hj
        (by omega) b (by omega) (by omega)
      refine ⟨Xᶜ,by omega,?_⟩
      exact Eq.mpr (congrArg (fun S : Set V => b ≤ chi (G.induce S)) (show (Xᶜ : Set V)ᶜ = X from compl_compl X)) hxb

def Split82ConeType (V : Type u) : ℕ→Type u
  | 0 => V
  | j+1 => Split82ConeType V j ⊕ PUnit.{u+1}

def split82ConeGraph {V : Type u} (G : SimpleGraph V) :
    (j : ℕ)→SimpleGraph (Split82ConeType V j)
  | 0 => G
  | j+1 => cone (split82ConeGraph G j)

theorem split82_cone_finite {V : Type u} [Finite V] (j : ℕ) :
    Finite (Split82ConeType V j) := by
  induction j with
  | zero => exact (inferInstance : Finite V)
  | succ j ih =>
    let _ : Finite (Split82ConeType V j) := ih
    change Finite (Split82ConeType V j ⊕ PUnit.{u+1})
    infer_instance

theorem split82_iterated_cone {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : Split82Certificate G) (j : ℕ) :
    Split82Certificate (split82ConeGraph G j) ∧ chi (split82ConeGraph G j)=chi G+j := by
  induction j with
  | zero => exact ⟨h,by change chi G=chi G+0; exact (Nat.add_zero _).symm⟩
  | succ j ih =>
    let _ : Finite (Split82ConeType V j) := split82_cone_finite j
    refine ⟨split82_cone_certificate _ ih.1,?_⟩
    change chi (cone (split82ConeGraph G j))=chi G+(j+1)
    calc
      chi (cone (split82ConeGraph G j)) = chi (split82ConeGraph G j)+1 := chi_cone _
      _ = chi G+(j+1) := by rw [ih.2,Nat.add_assoc]

end DoubleCritical
