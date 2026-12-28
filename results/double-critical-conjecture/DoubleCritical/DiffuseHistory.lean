module

public import DoubleCritical.SequentialExposure
public import DoubleCritical.RecognitionFromBadEvents
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Equiv.Prod

@[expose] public section
namespace DoubleCritical.FiniteExposure

/-- Literal nested History equals a dependent finite tuple; no sampling
    distribution premise. -/
def historyTupleEquiv (Ω : ℕ → Type*) : (n : ℕ) →
    History Ω n ≃ (∀ i : Fin n, Ω i.val)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun x => @Subsingleton.elim PUnit inferInstance PUnit.unit x
      right_inv := fun _ => funext (fun i => Fin.elim0 i) }
  | n+1 =>
    ((Equiv.prodCongr (historyTupleEquiv Ω n) (Equiv.refl (Ω n))).trans
      (Equiv.prodComm _ _)).trans (Fin.snocEquiv (fun i : Fin (n+1) => Ω i.val))

/-- Separate chosen distinct block coordinates from every untouched one.
    The embedding is constructed from stable unmarked vertices, never assumed
    for arbitrary tuples in the final union. -/
noncomputable def splitSelectedPi {B : Type*} {n : ℕ}
    (e : Fin n ↪ B) (A : B → Type*) :
    (∀ b, A b) ≃ ( (∀ i : Fin n, A (e i)) ×
      (∀ b : {b // b ∉ Set.range e}, A b.val)) := by
  classical
  let er : Fin n ≃ Set.range e := Equiv.ofInjective e e.injective
  exact (Equiv.piEquivPiSubtypeProd (fun b => b ∈ Set.range e) A).trans
    (Equiv.prodCongr (Equiv.piCongrLeft (fun b : Set.range e => A b.val) er).symm
      (Equiv.refl _))

/-- Full-cardinality transfer through an actual product reindexing.
    No stochastic axiom, no discarded coordinates. -/
theorem product_event_ratio {Ω U V : Type*} [Fintype Ω]
    [Fintype U] [Fintype V] (e : Ω ≃ U × V)
    (F : Finset Ω) (T : Finset U) (d u : ℕ)
    (h : ∀ x ∈ F, (e x).1 ∈ T)
    (hT : T.card*d ≤ Fintype.card U*u) :
    F.card*d ≤ Fintype.card Ω*u := by
  classical
  have hsub : F.map e.toEmbedding ⊆ T ×ˢ (Finset.univ : Finset V) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_product.mpr ⟨h x hx,Finset.mem_univ _⟩
  calc
    _ = (F.map e.toEmbedding).card*d := by rw [Finset.card_map]
    _ ≤ (T ×ˢ (Finset.univ : Finset V)).card*d :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = (T.card*d)*Fintype.card V := by
      rw [Finset.card_product,Finset.card_univ]
      ac_rfl
    _ ≤ (Fintype.card U*u)*Fintype.card V := Nat.mul_le_mul_right _ hT
    _ = _ := by rw [Fintype.card_congr e,Fintype.card_prod]; ac_rfl

/-- Exponent weakening requires a verified ratio numerator≤denominator. -/
theorem weaken_power_ratio (a N d u k l : ℕ)
    (hd : 0<d) (hud : u≤d) (hkl : k≤l)
    (h : a*d^l ≤ N*u^l) : a*d^k ≤ N*u^k := by
  have hl : l=k+(l-k) := by omega
  rw [hl,pow_add,pow_add] at h
  have hm : (a*d^k)*d^(l-k) ≤ (N*u^k)*d^(l-k) := by
    calc
      _ = a*(d^k*d^(l-k)) := by ac_rfl
      _ ≤ N*(u^k*u^(l-k)) := h
      _ = (N*u^k)*u^(l-k) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hud _)
  exact Nat.le_of_mul_le_mul_right hm (Nat.pow_pos hd)

end DoubleCritical.FiniteExposure

namespace DoubleCritical.PhaseData
open DoubleCritical.FiniteExposure

variable {V P B K : Type*}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
/-- Use the literal 200-set, not a random order. Each bad set has at least
    one deterministic ordering; later take a union over *all* tuple functions. -/
theorem diffuse_ordered (h : D.BadDiffuse200) :
    ∃ S : Finset V, ∃ e : Fin 200 ↪ V,
      S.card=200 ∧ (∀ i,e i ∈ S) ∧ Function.Injective (fun i => D.block (e i)) ∧
      Disjoint S D.marks ∧ D.Stable S ∧
      ∀ π b,(S ∩ D.bin π b).card≤31 := by
  classical
  obtain ⟨S,hcard,hmark,hstable,hcap⟩ := h
  let g : S ≃ Fin 200 := Fintype.equivFinOfCardEq (by simpa using hcard)
  let e : Fin 200 ↪ V := g.symm.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩
  have he : ∀ i,e i∈S := fun i => (g.symm i).property
  refine ⟨S,e,hcard,he,?_,hmark,hstable,hcap⟩
  intro i j hij
  by_contra hne
  have hn : e i≠e j := fun h => hne (e.injective h)
  have hnm : e i∉D.marks := fun h => Finset.disjoint_left.mp hmark (he i) h
  exact D.stable_pair_different_blocks S hstable (he i) (he j) hnm hn hij

/-- Exactly the earlier vertices, with no duplicate block/vertex. -/
def orderedPredecessors (e : Fin 200 ↪ V) (i : Fin 200) : Finset V :=
  (Finset.univ : Finset (Fin i.val)).map
    (⟨fun j : Fin i.val => e ⟨j.val,lt_trans j.isLt i.isLt⟩,
      fun _ _ h => Fin.ext (congrArg (fun x : Fin 200 => x.val) (e.injective h))⟩ : Fin i.val ↪ V)

omit [Fintype V] [DecidableEq V] in
theorem orderedPredecessors_card (e : Fin 200 ↪ V) (i : Fin 200) :
    (orderedPredecessors e i).card=i.val := by
  rw [orderedPredecessors,Finset.card_map,Finset.card_univ,Fintype.card_fin]

/-- In each phase, earlier vertices actually sharing a bin with u. -/
noncomputable def priorPhaseMatches (prev : Finset V) (u : V) (π : P) : Finset V := by
  classical
  exact prev.filter (fun x => ∃ b, u∈D.bin π b ∧ x∈D.bin π b)

noncomputable def matchedPriorPhases (prev : Finset V) (u : V) : Finset P := by
  classical
  exact Finset.univ.filter (fun π => (D.priorPhaseMatches prev u π).Nonempty)

omit [Fintype V] in
/-- Exact deterministic phase count needed for the independent-coordinate
    bound on a fresh block. -/
theorem diffuse_required_phases (S : Finset V) (e : Fin 200 ↪ V)
    (he : ∀ i,e i∈S) (hmark : Disjoint S D.marks) (hstable : D.Stable S)
    (hcap : ∀ π b,(S∩D.bin π b).card≤31) (i : Fin 200) :
    requiredPhaseCount i.val ≤
      (D.matchedPriorPhases (orderedPredecessors e i) (e i)).card := by
  classical
  let prev := orderedPredecessors e i
  let phases := D.matchedPriorPhases prev (e i)
  let hitSets := D.priorPhaseMatches prev (e i)
  have hprev : ∀ x∈prev, x∈S ∧ x≠e i := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    refine ⟨he _,?_⟩
    intro eq
    have ev := congrArg Fin.val (e.injective eq)
    exact (ne_of_lt j.isLt) ev
  have hall : prev ⊆ phases.biUnion hitSets := by
    intro x hx
    have hnm : x∉D.marks := fun h => Finset.disjoint_left.mp hmark (hprev x hx).1 h
    obtain ⟨π,b,hu,hxb⟩ := D.stable_pair_shares_bin S hstable
      (hprev x hx).1 (he i) hnm (hprev x hx).2
    have hm : x∈hitSets π := Finset.mem_filter.mpr ⟨hx,b,hu,hxb⟩
    exact Finset.mem_biUnion.mpr
      ⟨π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hm⟩⟩,hm⟩
  have hc : ∀ π∈phases,(hitSets π).card≤31 := by
    intro π hp
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨b,hu,_⟩ := (Finset.mem_filter.mp hx).2
    have hsub : hitSets π ⊆ S∩D.bin π b := by
      intro y hy
      obtain ⟨c,huc,hyc⟩ := (Finset.mem_filter.mp hy).2
      have hcb : c=b := by
        by_contra hn
        exact Finset.disjoint_left.mp (D.binsDisjoint π c b hn) huc hu
      exact Finset.mem_inter.mpr ⟨(hprev y (Finset.mem_filter.mp hy).1).1,hcb ▸ hyc⟩
    exact (Finset.card_le_card hsub).trans (hcap π b)
  have hh := matched_phase_lower_bound prev phases hitSets hall hc
  change requiredPhaseCount i.val ≤ phases.card
  rw [show prev.card=i.val from orderedPredecessors_card e i] at hh
  unfold requiredPhaseCount
  omega

end DoubleCritical.PhaseData
