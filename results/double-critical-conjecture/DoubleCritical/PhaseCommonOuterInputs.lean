module

public import DoubleCritical.PhaseOuterTarget
public import DoubleCritical.ConstructedLocalExtension
public import DoubleCritical.CommonBitExtension
public import DoubleCritical.PhaseBitProperty

/-! Common old-join input assembly for the actual selected phase graph.
The width premise is the local numerical budget already proved separately:
it does not count the R-dependent outer target list. Every strict target
is realized on exactly the same old join. -/

@[expose] public section
namespace DoubleCritical.PhaseData

open DoubleCritical.ProductIsolation
open scoped BigOperators
universe u v w z
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B] [Nonempty P]
variable (D : PhaseData V P B K)
variable {p s q h : ℕ} (H : D.Conditions p s q h)
variable (S : D.Separators H)

omit [Fintype I] [DecidableEq I] [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P] in
def phaseOuterMark (i : I) : D.marks ↪ I × V :=
  ⟨fun x => (i,x.val),fun _ _ he => Subtype.ext (congrArg Prod.snd he)⟩

include H S in
theorem phase_outer_target_extension (β : V→Bool) (hbit : BitProperty D.graph β)
    (i₀ : I) (hs : s=9*p) (hp : 2≤p) (hh : 2≤h)
    (hfit : ∀ (ρ : P) (X : Finset V), X.card≤h →
      ∀ (j : ℕ) (width : Fin (Fintype.card (D.ObstructionIndices ρ X))→ℕ),
        2^j<12*Fintype.card (D.Labels ρ X)*(Fintype.card (D.ObstructionIndices ρ X)+3) →
        (∀ g,width g≤96*j) → (∑ g,width g)+1≤Fintype.card I)
    (tgt : OuterTargets (copyJoin (I:=I) D.graph) D.prescribedMarkedGraph D.markedRecognition) :
    ∃ (A : Type) (_ : Fintype A) (N : A→Set (I×V)),
      IsExtension (copyJoin D.graph) N ∧
      chi (deleteVertices (extensionGraph (copyJoin D.graph) N)
        (joinVertexSet (outerTargetSet (D.phaseOuterMark i₀) tgt) ∅)) =
      chi (deleteVertices (copyJoin D.graph) (outerTargetSet (D.phaseOuterMark i₀) tgt)) := by
  classical
  cases tgt with
  | inl e =>
    obtain ⟨i,x,y,hx,hy,ha,hl⟩ := outer_loss_one_edge_same_factor hbit.1 e
    let X : Finset V := {x,y}
    have hset : (X:Set V) = {x,y} := by
      ext v
      simp [X]
    have hcard : X.card≤h := by
      simpa [X,D.graph.ne_of_adj ha] using hh
    obtain ⟨ρ,hReq⟩ := D.edge_target_lemma52 H S hs hp hh x y ha hl
    have hReq' : RequestConditions D.graph (X:Set V)
        (D.indexedObstruction ρ X) (D.allowedSet ρ X) := by
      simpa only [hset,X] using hReq
    obtain ⟨A,enum,N,hN,hcost⟩ :=
      constructed_local_extension D.graph β hbit i (X:Set V)
        (D.indexedObstruction ρ X) (D.allowedSet ρ X) hReq' (hfit ρ X hcard)
    have ht : outerTargetSet (J:=copyJoin (I:=I) D.graph) (H:=D.prescribedMarkedGraph)
          (r:=D.markedRecognition) (D.phaseOuterMark i₀) (Sum.inl e) =
        (fun v : V => (i,v)) '' (X:Set V) := by
      change {e.val.1,e.val.2} = _
      rw [hx,hy,hset]
      ext z
      simp
    rw [ht]
    exact ⟨A,enum,N,hN,hcost⟩
  | inr e =>
    let X := D.markedTargetFinset e.val
    have hcard : X.card≤h := D.markedTargetFinset_card H e.val
    obtain ⟨ρ,hReq⟩ := D.marked_target_lemma52 H S hs hp e.val e.property
    obtain ⟨A,enum,N,hN,hcost⟩ :=
      constructed_local_extension D.graph β hbit i₀ (X:Set V)
        (D.indexedObstruction ρ X) (D.allowedSet ρ X) hReq (hfit ρ X hcard)
    have ht : outerTargetSet (J:=copyJoin (I:=I) D.graph) (H:=D.prescribedMarkedGraph)
          (r:=D.markedRecognition) (D.phaseOuterMark i₀) (Sum.inr e) =
        (fun v : V => (i₀,v)) '' (X:Set V) := by
      change (fun v : D.marks => (i₀,v.val)) '' e.val = _
      change _ = (fun v : V => (i₀,v)) '' (D.markedTargetFinset e.val:Set V)
      rw [D.markedTargetFinset_coe,Set.image_image]
    rw [ht]
    exact ⟨A,enum,N,hN,hcost⟩

include H S in
theorem phase_common_outer_inputs (β : V→Bool) (hbit : BitProperty D.graph β)
    (i₀ j₀ : I) (hij : j₀≠i₀) (hs : s=9*p) (hp : 2≤p) (hh : 2≤h)
    (hfit : ∀ (ρ : P) (X : Finset V), X.card≤h →
      ∀ (j : ℕ) (width : Fin (Fintype.card (D.ObstructionIndices ρ X))→ℕ),
        2^j<12*Fintype.card (D.Labels ρ X)*(Fintype.card (D.ObstructionIndices ρ X)+3) →
        (∀ g,width g≤96*j) → (∑ g,width g)+1≤Fintype.card I) :
    let J := copyJoin (I:=I) D.graph
    let Q := OuterTargets J D.prescribedMarkedGraph D.markedRecognition
    let X : Q→Set (I×V) := outerTargetSet (D.phaseOuterMark i₀)
    ∃ (Aline : Q→Type) (_ : ∀ t,Fintype (Aline t)) (NX : ∀ t,Aline t→Set (I×V)),
      IsExtension J (commonBitNeighborhood D.graph i₀ β) ∧
      (∀ t,IsExtension J (NX t)) ∧
      (∀ t,chi (deleteVertices (extensionGraph J (NX t))
        (joinVertexSet (X t) (∅ : Set (Aline t)))) = chi (deleteVertices J (X t))) ∧
      Fintype.card Q ≤ (Fintype.card I * Fintype.card V)^2 + 2^h ∧
      (∀ x y : I×V,J.Adj x y → loss J {x,y}=1 → ∃ t,X t={x,y}) := by
  classical
  dsimp only
  have each (tgt : OuterTargets (copyJoin (I:=I) D.graph)
      D.prescribedMarkedGraph D.markedRecognition) :=
    D.phase_outer_target_extension H S β hbit i₀ hs hp hh hfit tgt
  choose Aline enum NX hNX hcost using each
  refine ⟨Aline,enum,NX,commonBitExtension D.graph β hbit i₀ j₀ hij,hNX,hcost,?_,?_⟩
  · have hb := outerTargets_card_le (copyJoin (I:=I) D.graph)
        D.prescribedMarkedGraph D.markedRecognition
    rw [Fintype.card_prod] at hb
    have hm : Fintype.card D.marks≤h := by
      rw [Fintype.card_coe]
      exact H.markedCard
    exact hb.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hm) _)
  · intro x y ha hl
    exact outerTargets_cover_edges (D.phaseOuterMark i₀) x y ha hl

include S in
/-- The actual selected types supply the bit property; no additional
bit assignment or extension existence is assumed. -/
theorem phase_common_outer_inputs_from_types (T : D.Types H)
    (i₀ j₀ : I) (hij : j₀≠i₀) (hs : s=9*p) (hh : 2≤h)
    (hfit : ∀ (ρ : P) (X : Finset V), X.card≤h →
      ∀ (j : ℕ) (width : Fin (Fintype.card (D.ObstructionIndices ρ X))→ℕ),
        2^j<12*Fintype.card (D.Labels ρ X)*(Fintype.card (D.ObstructionIndices ρ X)+3) →
        (∀ g,width g≤96*j) → (∑ g,width g)+1≤Fintype.card I) :
    let J := copyJoin (I:=I) D.graph
    let Q := OuterTargets J D.prescribedMarkedGraph D.markedRecognition
    let X : Q→Set (I×V) := outerTargetSet (D.phaseOuterMark i₀)
    ∃ (Aline : Q→Type) (_ : ∀ t,Fintype (Aline t)) (NX : ∀ t,Aline t→Set (I×V)),
      IsExtension J (commonBitNeighborhood D.graph i₀ (D.vertexType H T)) ∧
      (∀ t,IsExtension J (NX t)) ∧
      (∀ t,chi (deleteVertices (extensionGraph J (NX t))
        (joinVertexSet (X t) (∅ : Set (Aline t)))) = chi (deleteVertices J (X t))) ∧
      Fintype.card Q ≤ (Fintype.card I * Fintype.card V)^2 + 2^h ∧
      (∀ x y : I×V,J.Adj x y → loss J {x,y}=1 → ∃ t,X t={x,y}) :=
  D.phase_common_outer_inputs H S (D.vertexType H T)
    (D.bitProperty_of_phase_conditions H T S hs) i₀ j₀ hij hs T.specialAtLeastTwo hh hfit

end DoubleCritical.PhaseData
