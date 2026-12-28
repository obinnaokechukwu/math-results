module

public import DoubleCritical.ExactProposition41
public import DoubleCritical.Lemma51FullRealization
public import DoubleCritical.Lemma52Contextual
public import DoubleCritical.PhaseOuterGeometry
public import DoubleCritical.SimultaneousExtensionTheorem
public import DoubleCritical.ConsecutiveCubeDimensions
public import DoubleCritical.JoinExtension
public import DoubleCritical.CopyJoinLoss
public import DoubleCritical.SlotFilling
public import DoubleCritical.FixedPointRequestLists
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace DoubleCritical.FixedPointRequests
open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants
open DoubleCritical.SpecialForms DoubleCritical.ProductIsolation
open scoped BigOperators

def EdgeRequestSupply {W : Type} (P : SimpleGraph W) : Prop :=
  ∀ x y : W, P.Adj x y → loss P {x,y}=1 →
    ∃ (I L : Type) (_ : Fintype I) (_ : Fintype L)
      (B : I→Finset L) (Q : L→Set W), RequestConditions P {x,y} B Q

theorem fixed96_bit_request_supply :
    ∃ (W : Type) (_ : Fintype W) (P : SimpleGraph W) (β : W→Bool),
      BitProperty P β ∧ EdgeRequestSupply P := by
  classical
  let fieldF : Fintype (Lemma51Field 96) := lemma51FieldFintype 96
  let fieldDec : DecidableEq (Lemma51Field 96) := Classical.decEq _
  obtain ⟨b₀,A,hc,hroom,hd,hclique,ω,H,T,S,_,_,_,_,_,_,_,_⟩ :=
    lemma51_unmarked_realization96
  let D := sampleGraph A hc hroom hd (⊥ : SimpleGraph (TernaryWord 96)) hclique ω
  let H96 : D.Conditions p96 s96 q96 3 := H
  let T96 : D.Types H96 := T
  let S96 : D.Separators H96 := S
  let phaseNonempty : Nonempty (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96) := by
    obtain ⟨π,_⟩ := T96.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  refine ⟨Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96,
    inferInstance,D.graph,D.vertexType H96 T96,
    D.bitProperty_of_phase_conditions H96 T96 S96 (show s96=9*p96 from rfl),?_⟩
  intro x y ha hl
  let Y : Finset _ := {x,y}
  have hy : (Y : Set _)={x,y} := by ext v; simp [Y]
  have hcard : Y.card≤3 := by simp [Y,D.graph.ne_of_adj ha]
  have hdef : loss D.graph (Y : Set _) < chi (D.graph.induce (Y : Set _)) := by
    rw [hy,hl,D.chi_induced_edge x y ha]
    decide
  obtain ⟨_,_,ρ,hReq,_,_⟩ := D.lemma52_contextual H96 T96 S96
    (show s96=9*p96 from rfl) Y hcard hdef
  rw [←hy]
  exact ⟨D.ObstructionIndices ρ Y,D.Labels ρ Y,inferInstance,inferInstance,
    D.indexedObstruction ρ Y,D.allowedSet ρ Y,hReq⟩

theorem bit_graph_noncomplete {W : Type} [Finite W] (P : SimpleGraph W)
    (β : W→Bool) (hbit : BitProperty P β) : P≠⊤ := by
  intro htop
  obtain ⟨C⟩ := colorable_chi P
  obtain ⟨i,hi⟩ := hbit.2.2.1 C
  obtain ⟨x,hx⟩ := hbit.2.1 (!i)
  obtain ⟨y,hy,he⟩ := hi (C x)
  have hyx : y=x := by
    by_contra hn
    have ha : P.Adj y x := by rw [htop]; exact hn
    exact C.valid ha he
  subst y
  change β x = !i at hx
  change β x = i at hy
  cases i <;> simp_all

/-- Local stable extension exactly realizes the target cost. -/
def LocalCost {V : Type} (J : SimpleGraph V) (X : Set V) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (N : A→Set V),
    IsExtension J N ∧
    chi (deleteVertices (extensionGraph J N) (joinVertexSet X (∅ : Set A)))=
      chi (deleteVertices J X)

theorem localCost_transport {V W : Type} [Finite V] [Finite W]
    {J : SimpleGraph V} {K : SimpleGraph W} (e : J ≃g K) (X : Set V)
    (h : LocalCost J X) : LocalCost K (e '' X) := by
  obtain ⟨A,enum,N,hN,hcost⟩ := h
  let _ : Fintype A := enum
  exact ⟨A,enum,transportNeighborhood e N,isExtension_transport e N hN,
    target_cost_transport e N X hcost⟩

theorem finite_uniform_nat_bound {T : Type} [Fintype T] {R : T→ℕ→Prop}
    (h : ∀ t,∃ b : ℕ,∀ n : ℕ,b≤n → R t n) :
    ∃ b : ℕ,∀ n : ℕ,b≤n → ∀ t,R t n := by
  classical
  choose bound hbound using h
  refine ⟨∑ t,bound t,?_⟩
  intro n hn t
  have hle : bound t ≤ ∑ t,bound t :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (bound j)) (Finset.mem_univ t)
  exact hbound t n (hle.trans hn)

/-- The optional H=PEmpty factor in Prop4.1 has no vertices and can
be removed without changing either the marked F images or target costs. -/
def fLocalIso {V W : Type} (F : SimpleGraph V) (P : SimpleGraph W) (m : ℕ) :
    join F (join (copyJoin (I:=Fin m) P) (⊥ : SimpleGraph PEmpty)) ≃g
      join F (copyJoin (I:=Fin m) P) where
  toEquiv := Equiv.sumCongr (Equiv.refl V) (Equiv.sumEmpty (Fin m×W) PEmpty)
  map_rel_iff' := by
    rintro (x|x|x) (y|y|y)
    · rfl
    · rfl
    · exact y.elim
    · rfl
    · rfl
    · exact y.elim
    · exact x.elim
    · exact x.elim
    · exact x.elim

theorem fLocalIso_target {V W : Type} (F : SimpleGraph V) (P : SimpleGraph W)
    (m : ℕ) (X : Set V) :
    fLocalIso F P m '' joinVertexSet X ∅ =
      joinVertexSet X (∅ : Set (Fin m×W)) := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases y with x|y
    · exact hy
    · exact False.elim hy
  · intro hz
    rcases z with x|z
    · exact ⟨Sum.inl x,hz,rfl⟩
    · exact False.elim hz

/-- Distinguish actual bit copy i, use every other bit copy exactly
once, and retain F as the completely joined additional factor.
The graph on the right is the same common old graph for every i. -/
def pLocalIso {V W : Type} (F : SimpleGraph V) (P : SimpleGraph W)
    {m : ℕ} (i : Fin (m+1)) (e : Fin m ≃ OtherCopies i) :
    join P (join (copyJoin (I:=Fin m) P) F) ≃g
      join F (copyJoin (I:=Fin (m+1)) P) where
  toEquiv :=
    (Equiv.sumCongr (Equiv.refl W)
      (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl W)) (Equiv.refl V))).trans
      ((Equiv.sumAssoc W (OtherCopies i×W) V).symm.trans
        ((Equiv.sumComm (W⊕(OtherCopies i×W)) V).trans
          (Equiv.sumCongr (Equiv.refl V) (splitCopyEquiv i).symm)))
  map_rel_iff' := by
    rintro (x|⟨j,x⟩|x) (y|⟨k,y⟩|y)
    · change (i≠i ∨ P.Adj x y) ↔ P.Adj x y
      simp
    · change (i≠(e k).val ∨ P.Adj x y) ↔ True
      simp [Ne.symm (e k).property]
    · rfl
    · change ((e j).val≠i ∨ P.Adj x y) ↔ True
      simp [(e j).property]
    · change ((e j).val≠(e k).val ∨ P.Adj x y) ↔ (j≠k ∨ P.Adj x y)
      have he : (e j).val=(e k).val ↔ j=k :=
        ⟨fun h => e.injective (Subtype.ext h),fun h => congrArg (fun t => (e t).val) h⟩
      simp [he]
    · rfl
    · rfl
    · rfl
    · rfl

theorem pLocalIso_target {V W : Type} (F : SimpleGraph V) (P : SimpleGraph W)
    {m : ℕ} (i : Fin (m+1)) (e : Fin m ≃ OtherCopies i) (X : Set W) :
    pLocalIso F P i e '' joinVertexSet X ∅ =
      (fun x : W => (Sum.inr (i,x) : V⊕(Fin (m+1)×W))) '' X := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases y with x|y
    · exact ⟨x,hy,rfl⟩
    · exact False.elim hy
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Sum.inl x,hx,rfl⟩

noncomputable def otherCopiesFin {m : ℕ} (i : Fin (m+1)) : Fin m ≃ OtherCopies i := by
  classical
  apply Fintype.equivOfCardEq
  rw [otherCopies_card i,Fintype.card_fin,Fintype.card_fin]
  omega

end DoubleCritical.FixedPointRequests
