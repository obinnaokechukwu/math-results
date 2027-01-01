module

public import DoubleCriticalV2.Realization.DirectRootContext
public import DoubleCritical.PhaseOuterTarget
public import DoubleCritical.MarkedOuterLossCore
public import DoubleCriticalV2.Final.DirectBudgets

/-! One-copy local targets in the revised §6. Loss-one edges are indexed by
their factor and their original ordered endpoints; strict marked targets
 occur only in the distinguished factor. This gives the linear target
budget N*n²+2^h. No old inner-join target extension is used. -/

@[expose] public section
namespace DoubleCritical.V2

open ProductIsolation
universe u v
variable {V : Type u} {M : Type v} [Fintype V] [Fintype M]
variable (F : SimpleGraph V) (H : SimpleGraph M) (r : Set M→ℕ)
variable {N : ℕ}

abbrev DirectTargets (N : ℕ) := (Fin N×LossOneEdges F) ⊕ MarkTargets H r

def directTargetFactor (i₀ : Fin N) : DirectTargets F H r N→Fin N
  | Sum.inl a => a.1
  | Sum.inr _ => i₀

def directLocalTarget (e : M↪V) : DirectTargets F H r N→Set V
  | Sum.inl a => {a.2.val.1,a.2.val.2}
  | Sum.inr a => e '' a.val

def directGlobalTarget (i₀ : Fin N) (e : M↪V) (a : DirectTargets F H r N) :
    Set (Fin N×V) :=
  copyVertexMark (directTargetFactor F H r i₀ a) '' directLocalTarget F H r e a

theorem direct_target_card (h : ℕ) (hm : Fintype.card M≤h) :
    Fintype.card (DirectTargets F H r N)≤directTargetBound N (Fintype.card V) h := by
  classical
  have he : Fintype.card (LossOneEdges F)≤(Fintype.card V)^2 := by
    have he' : Fintype.card (LossOneEdges F)≤Fintype.card (V×V) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    simpa only [Fintype.card_prod,pow_two] using he'
  have hM : Fintype.card (MarkTargets H r)≤2^h := by
    have he' : Fintype.card (MarkTargets H r)≤Fintype.card (Set M) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [Fintype.card_set] at he'
    exact he'.trans (Nat.pow_le_pow_right (by decide) hm)
  change Fintype.card ((Fin N×LossOneEdges F) ⊕ MarkTargets H r) ≤ _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,directTargetBound]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ he) hM

/-- With no marks the strict-mark summand is empty, so Appendix A has
exactly the edge-only linear list budget (not an extra 2^h term). -/
theorem direct_unmarked_target_card [IsEmpty M] :
    Fintype.card (DirectTargets F H r N)≤N*(Fintype.card V)^2 := by
  classical
  let him : IsEmpty (MarkTargets H r) := ⟨fun a => by
    have h₀ : chi (H.induce a.val)=0 := chi_empty _
    have hh := a.property
    rw [h₀] at hh
    exact Nat.not_lt_zero _ hh⟩
  let _ : IsEmpty (MarkTargets H r) := him
  have he : Fintype.card (LossOneEdges F)≤(Fintype.card V)^2 := by
    have he' : Fintype.card (LossOneEdges F)≤Fintype.card (V×V) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    simpa only [Fintype.card_prod,pow_two] using he'
  have hc : Fintype.card (MarkTargets H r)=0 := Fintype.card_eq_zero_iff.mpr him
  change Fintype.card ((Fin N×LossOneEdges F) ⊕ MarkTargets H r) ≤ _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hc,Nat.add_zero]
  exact Nat.mul_le_mul_left _ he

omit [Fintype M] in
theorem direct_target_cover_edges (i₀ : Fin N) (e : M↪V)
    (hF : VertexCritical F) (x y : Fin N×V)
    (ha : (copyJoin F).Adj x y) (hl : loss (copyJoin F) {x,y}=1) :
    ∃ a : DirectTargets F H r N,directGlobalTarget F H r i₀ e a={x,y} := by
  classical
  obtain ⟨i,u,v,hx,hy,hAdj,hLoss⟩ := copyJoin_loss_one_targets F hF x y ha hl
  refine ⟨Sum.inl (i,⟨(u,v),hAdj,hLoss⟩),?_⟩
  rw [hx,hy]
  ext z
  simp [directGlobalTarget,directTargetFactor,directLocalTarget,copyVertexMark,copyMark]

omit [Fintype V] [Fintype M] in
theorem direct_target_cover_marks (i₀ : Fin N) (e : M↪V)
    (X : Set M) (hx : r X<chi (H.induce X)) :
    ∃ a : DirectTargets F H r N,
      directGlobalTarget F H r i₀ e a=copyMark i₀ e '' X := by
  refine ⟨Sum.inr ⟨X,hx⟩,?_⟩
  exact (copyMark_image i₀ e X).symm

end DoubleCritical.V2

namespace DoubleCritical.PhaseData

open ProductIsolation V2
universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B] [Nonempty P]
variable (D : PhaseData V P B K) {p s q h : ℕ}
variable (H : D.Conditions p s q h) (T : D.RootTypes H) (S : D.Separators H)
variable {N : ℕ}
local notation "Q" => DirectTargets D.graph D.prescribedMarkedGraph D.markedRecognition N
local notation "e" => (Function.Embedding.mk Subtype.val Subtype.val_injective : D.marks↪V)

noncomputable def directLocalFinset (a : Q) : Finset V :=
  match a with
  | Sum.inl x => {x.2.val.1,x.2.val.2}
  | Sum.inr x => D.markedTargetFinset x.val

omit [Fintype V] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P] in
theorem direct_local_finset_coe (a : Q) :
    (D.directLocalFinset a : Set V)=
      directLocalTarget D.graph D.prescribedMarkedGraph D.markedRecognition e a := by
  classical
  cases a with
  | inl x => ext v; simp [directLocalFinset,directLocalTarget]
  | inr x => exact D.markedTargetFinset_coe x.val

include H T S in
/-- Lemma 4.2, instantiated on all target occurrences, locally in the
one base F. The witness phase may differ by target, but both local
cardinality bounds stay independent of N. -/
theorem direct_target_requests (hs : s=9*p) (hh : 2≤h) (a : Q) :
    ∃ ρ : P,
      RequestConditions D.graph (D.directLocalFinset a : Set V)
        (D.indexedObstruction ρ (D.directLocalFinset a))
        (D.allowedSet ρ (D.directLocalFinset a)) ∧
      Fintype.card (D.Labels ρ (D.directLocalFinset a))≤Fintype.card V+h ∧
      Fintype.card (D.ObstructionIndices ρ (D.directLocalFinset a))≤
        Fintype.card P+h*(Fintype.card P+h+1) := by
  classical
  have hc : (D.directLocalFinset a).card≤h := by
    cases a with
    | inl a =>
      change ({a.2.val.1,a.2.val.2}:Finset V).card≤h
      simpa [D.graph.ne_of_adj a.2.property.1] using hh
    | inr a => exact D.markedTargetFinset_card H a.val
  have hd : loss D.graph (D.directLocalFinset a : Set V)<
      chi (D.graph.induce (D.directLocalFinset a : Set V)) := by
    cases a with
    | inl a =>
      rw [D.direct_local_finset_coe]
      change loss D.graph {a.2.val.1,a.2.val.2}<
        chi (D.graph.induce {a.2.val.1,a.2.val.2})
      rw [a.2.property.2,D.chi_induced_edge _ _ a.2.property.1]
      decide
    | inr a =>
      have h' := (D.phase_marked_profile H hs).2 a.val
      change loss D.graph (Subtype.val '' a.val) = D.markedRecognition a.val at h'
      rw [←D.markedTargetFinset_coe] at h'
      have hchi := chi_congr (D.markedTargetIso a.val)
      change loss D.graph (D.markedTargetFinset a.val : Set V)<
        chi (D.graph.induce (D.markedTargetFinset a.val : Set V))
      rw [h',←hchi]
      exact a.property
  exact (D.lemma42_root_contextual H T S hs (D.directLocalFinset a) hc hd).2.2

end DoubleCritical.PhaseData
