module

public import DoubleCritical.ProductObstruction

/-! Exact coloring transport for the target and endpoint-deletion part
of Proposition 4.1. All deleted vertices are literal graph subtypes;
a surviving added vertex is colored with a color actually absent from
its retained old neighborhood. Added vertices are stable by definition. -/

@[expose] public section
namespace DoubleCritical.ProductIsolation

/-- Independent deletion of old and new vertices of the stable extension. -/
theorem extend_after_deletion {V A K : Type*} {J : SimpleGraph V} {N : A→Set V}
    (X : Set V) (Y : Set A) (C : (deleteVertices J X).Coloring K)
    (c : (Yᶜ : Set A)→K)
    (h : ∀ a : (Yᶜ : Set A), ∀ v : (Xᶜ : Set V), v.val∈N a.val → C v≠c a) :
    Nonempty ((deleteVertices (extensionGraph J N) (joinVertexSet X Y)).Coloring K) := by
  let col : ((joinVertexSet X Y)ᶜ : Set (V⊕A))→K :=
    fun z => match z with
    | ⟨Sum.inl v,hv⟩ => C ⟨v,hv⟩
    | ⟨Sum.inr a,ha⟩ => c ⟨a,ha⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  rintro ⟨x|x,hx⟩ ⟨y|y,hy⟩ hadj he
  · exact C.valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) hadj he
  · exact h ⟨y,hy⟩ ⟨x,hx⟩ hadj he
  · exact h ⟨x,hx⟩ ⟨y,hy⟩ hadj he.symm
  · exact hadj

/-- A local color class in the intact bit-copy optimum; choose it by the
actual BitProperty, not a presumed bipartite palette. -/
noncomputable def chooseIntactBitColoring {W : Type*} [Finite W]
    {P : SimpleGraph W} {β : W→Bool} (hbit : BitProperty P β) (i : Bool) :
    P.Coloring (Fin (chi P)) := Classical.choose (intact_bit_has_class hbit i)

theorem chosenIntactBitServed {W : Type*} [Finite W]
    {P : SimpleGraph W} {β : W→Bool} (hbit : BitProperty P β) (i : Bool) :
    Served (chooseIntactBitColoring hbit i) (bitNeighborhood β i) :=
  Classical.choose_spec (intact_bit_has_class hbit i)

/-- For the target delete X solely inside F. A finite coloring of the
literal target-deleted realized graph uses exactly the sum palette of
one optimal F-X coloring, one optimal coloring of every bit copy, and H. -/
theorem target_coloring {V W E L : Type*} [Fintype V] [Fintype W] [Fintype E]
    {b ell : ℕ} {width : Fin b→ℕ} (S : ReportSystem L b ell width) (he : 0<ell)
    (Q : L→Set V) (β : W→Bool) (extra : ℕ)
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E)
    (hbit : BitProperty P β) (X : Set V)
    (C : (deleteVertices F X).Coloring (Fin (chi (deleteVertices F X))))
    (D : Set L) (hD : ∀ g,∃ l∈S.blocks g,l∈D)
    (hserved : ∀ l∈D,ServedAfterDeletion C (Q l)) :
    (deleteVertices (realizedGraph S Q β extra F P H)
      (joinVertexSet (joinVertexSet X (∅ : Set ((Slots width extra×W)⊕E))) ∅)).Colorable
      (chi (deleteVertices F X) + Fintype.card (Slots width extra)*chi P + chi H) := by
  classical
  obtain ⟨w,_,hw⟩ := target_word S he D hD
  let part : Slots width extra→Bool := fun i =>
    match i with
    | Sum.inl ⟨g,k⟩ => w g k
    | Sum.inr _ => false
  let CP : ∀ i : Slots width extra,P.Coloring (Fin (chi P)) :=
    fun i => chooseIntactBitColoring hbit (part i)
  obtain ⟨CH⟩ := colorable_chi H
  let K := Fin (chi (deleteVertices F X)) ⊕
    ((Slots width extra×Fin (chi P)) ⊕ Fin (chi H))
  let R : Set (OldVertices V W E width extra) := joinVertexSet X ∅
  let oldCol : (Rᶜ : Set (OldVertices V W E width extra))→K :=
    fun z => match z with
    | ⟨Sum.inl v,hv⟩ => Sum.inl (C ⟨v,hv⟩)
    | ⟨Sum.inr (Sum.inl (i,x)),_⟩ => Sum.inr (Sum.inl (i,CP i x))
    | ⟨Sum.inr (Sum.inr x),_⟩ => Sum.inr (Sum.inr (CH x))
  have oldValid : ∀ x y : (Rᶜ : Set (OldVertices V W E width extra)),
      (deleteVertices (productBase width extra F P H) R).Adj x y →
      oldCol x≠oldCol y := by
    rintro ⟨x|⟨⟨i,x⟩|x⟩,hx⟩ ⟨y|⟨⟨j,y⟩|y⟩,hy⟩ hadj hcol
    · exact C.valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) hadj (Sum.inl.inj hcol)
    · cases hcol
    · cases hcol
    · cases hcol
    · have eqij : i=j := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hcol))
      subst j
      rcases hadj with h|h
      · exact h rfl
      · exact (CP i).valid h (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hcol)))
    · cases (Sum.inr.inj hcol)
    · cases hcol
    · cases (Sum.inr.inj hcol)
    · exact CH.valid hadj (Sum.inr.inj (Sum.inr.inj hcol))
  let oldC : (deleteVertices (productBase width extra F P H) R).Coloring K :=
    SimpleGraph.Coloring.mk oldCol (fun h => oldValid _ _ h)
  have canColor (a : ProductVertex S) :
      ∃ c : K, ∀ z : (Rᶜ : Set (OldVertices V W E width extra)),
        z.val∈productNeighbors (E:=E) S Q β extra a → oldC z≠c := by
    by_cases hactive : Active a.val w
    · obtain ⟨v,hv⟩ := hserved (label S a.val) (hw a.val a.property hactive)
      refine ⟨Sum.inl (C v),?_⟩
      rintro ⟨x|x,hx⟩ hadj hcolor
      · exact hadj (hv ⟨x,hx⟩ (Sum.inl.inj hcolor))
      · rcases x with ⟨i,x⟩|x <;> cases hcolor
    · obtain ⟨g,k,hno⟩ := inactive_bit_nonadjacent (E:=E) S Q β extra a w hactive
      let i : Slots width extra := Sum.inl ⟨g,k⟩
      obtain ⟨v,hv⟩ := chosenIntactBitServed hbit (part i)
      refine ⟨Sum.inr (Sum.inl (i,CP i v)),?_⟩
      rintro ⟨x|x,hx⟩ hadj hcolor
      · cases hcolor
      · rcases x with ⟨j,x⟩|x
        · have e : j=i := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hcolor))
          subst j
          have hc : CP i x=CP i v := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hcolor))
          exact hno x (hv x hc) hadj
        · cases (Sum.inr.inj hcolor)
  choose c hc using canColor
  have hex := extend_after_deletion R (∅ : Set (ProductVertex S)) oldC
    (fun a => c a.val) (fun a z => hc a.val z)
  obtain ⟨col⟩ := hex
  have hcard : Fintype.card K =
      chi (deleteVertices F X)+Fintype.card (Slots width extra)*chi P+chi H := by
    simp [K,Nat.add_assoc]
  rw [←hcard]
  exact col.colorable

end DoubleCritical.ProductIsolation
