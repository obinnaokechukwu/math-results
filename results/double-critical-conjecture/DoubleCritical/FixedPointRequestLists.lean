module

public import DoubleCritical.FixedPointRequests
public import Mathlib.Data.Fintype.Powerset
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace DoubleCritical.FixedPointRequests
open ProductIsolation
variable {V : Type*}

theorem rounds_descend (F : SimpleGraph V) (n : ℕ) :
    iter F (n+1) ⊆ iter F n :=
  round_subset F (iter F n)

theorem rounds_stabilize [Finite V] (F : SimpleGraph V) :
    ∃ n : ℕ, round F (iter F n) = iter F n := by
  classical
  let _ := Fintype.ofFinite V
  let S : ℕ → Finset (Set V) :=
    fun n => Finset.univ.filter (fun Q => Q ∈ iter F n)
  by_contra hno
  have hlt : ∀ n : ℕ, (S (n+1)).card < (S n).card := by
    intro n
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro Q hQ
      have hmem : Q ∈ iter F (n+1) := by simpa [S] using hQ
      have hmem' := rounds_descend F n hmem
      simpa [S] using hmem'
    · intro he
      apply hno
      refine ⟨n,?_⟩
      ext Q
      change Q ∈ iter F (n+1) ↔ Q ∈ iter F n
      have hh : Q ∈ S (n+1) ↔ Q ∈ S n := by rw [he]
      simpa [S] using hh
  have hbudget : ∀ n : ℕ, (S n).card+n ≤ (S 0).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := hlt n
      omega
  have h := hbudget ((S 0).card+1)
  omega

theorem rounds_at_fixed_family [Finite V] (F : SimpleGraph V) :
    ∃ n : ℕ, iter F n = LambdaStar F :=
  let ⟨n,hn⟩ := rounds_stabilize F
  ⟨n,stable_round_eq_star F n hn⟩

theorem rounds_eventually_constant [Finite V] (F : SimpleGraph V) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → iter F m = LambdaStar F := by
  obtain ⟨n,hn⟩ := rounds_at_fixed_family F
  refine ⟨n,?_⟩
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    change round F (iter F (n+k)) = LambdaStar F
    rw [ih (by omega),star_fixed F]

/-- The literal manuscript simplification: for a chosen optimum of F-z,
it suffices to retain every served request and the distinguished request. -/
theorem test_all_served_equiv (F : SimpleGraph V) (Γ : Set (Set V))
    (Q : Set V) (z : V) (hQ : Q ∈ Γ) :
    (∃ D : Set (Set V), D ⊆ Γ ∧ Q ∈ D ∧ Impossible F D ∧
       ∃ C : (deleteVertices F {z}).Coloring (Fin (chi (deleteVertices F {z}))),
         ∀ R ∈ D, R ≠ Q → ServedAfterDeletion C R) ↔
    (∃ C : (deleteVertices F {z}).Coloring (Fin (chi (deleteVertices F {z}))),
      Impossible F ({R | R ∈ Γ ∧ ServedAfterDeletion C R} ∪ {Q})) := by
  classical
  constructor
  · rintro ⟨D,hD,_,himp,C,hC⟩
    refine ⟨C,impossible_mono F ?_ himp⟩
    intro R hR
    by_cases he : R=Q
    · exact Or.inr he
    · exact Or.inl ⟨hD hR,hC R hR he⟩
  · rintro ⟨C,himp⟩
    refine ⟨{R | R ∈ Γ ∧ ServedAfterDeletion C R} ∪ {Q},?_,Or.inr rfl,himp,C,?_⟩
    · intro R hR
      rcases hR with hR|hR
      · exact hR.1
      · exact hR.symm ▸ hQ
    · intro R hR hne
      rcases hR with hR|hR
      · exact hR.2
      · exact False.elim (hne hR)

/-- Distinct proper requests themselves are labels; no multiplicity
is introduced or forgotten. -/
abbrev StarLabel (F : SimpleGraph V) := ↥(LambdaStar F)

abbrev Optimum (F : SimpleGraph V) := F.Coloring (Fin (chi F))

noncomputable def failureBlock (F : SimpleGraph V) [Fintype (StarLabel F)]
    (C : Optimum F) : Finset (StarLabel F) := by
  classical
  exact Finset.univ.filter (fun l => ¬ Served C l.val)

def underlyingRequests (F : SimpleGraph V) (D : Set (StarLabel F)) : Set (Set V) :=
  {Q | ∃ l : StarLabel F, l ∈ D ∧ l.val=Q}

def liftedRequests (F : SimpleGraph V) (D : Set (Set V)) : Set (StarLabel F) :=
  {l | l.val∈D}

theorem lifted_underlying (F : SimpleGraph V) {D : Set (Set V)}
    (hD : D ⊆ LambdaStar F) :
    underlyingRequests F (liftedRequests F D) = D := by
  ext Q
  constructor
  · rintro ⟨l,hl,he⟩
    exact he ▸ hl
  · intro hQ
    exact ⟨⟨Q,hD hQ⟩,hQ,rfl⟩

theorem underlying_subset_star (F : SimpleGraph V) (D : Set (StarLabel F)) :
    underlyingRequests F D ⊆ LambdaStar F := by
  rintro Q ⟨l,_,he⟩
  exact he ▸ l.property

theorem failure_transversal_iff (F : SimpleGraph V) [Fintype (StarLabel F)]
    (D : Set (StarLabel F)) :
    Transversal (failureBlock F) D ↔ Impossible F (underlyingRequests F D) := by
  classical
  constructor
  · intro h C
    obtain ⟨l,hl,hD⟩ := h C
    refine ⟨l.val,⟨l,hD,rfl⟩,?_⟩
    simpa [failureBlock] using hl
  · intro h C
    obtain ⟨Q,⟨l,hD,he⟩,hno⟩ := h C
    refine ⟨l,?_,hD⟩
    simp only [failureBlock,Finset.mem_filter,Finset.mem_univ,true_and]
    exact fun hserve => hno (he ▸ hserve)

theorem lower_request_conditions [Finite V] (F : SimpleGraph V)
    [Fintype (StarLabel F)] (hV : Nonempty V) (X : Set V)
    (hX : Qualifies F X) :
    RequestConditions F X (failureBlock F) (fun l : StarLabel F => l.val) := by
  classical
  constructor
  · intro l
    exact (star_passing F).1 l.val l.property
  · intro C
    let l : StarLabel F := ⟨∅,empty_request_in_star F hV⟩
    exact ⟨l,by simp [failureBlock,l,not_served_empty]⟩
  · intro C
    exact ⟨C,fun l hl => by simpa [failureBlock] using hl⟩
  · obtain ⟨D,hD,himp,C,hC⟩ := hX
    let E := liftedRequests F D
    have he : Impossible F (underlyingRequests F E) := by
      rw [lifted_underlying F hD]
      exact himp
    exact ⟨C,E,(failure_transversal_iff F E).mpr he,fun l hl => hC l.val hl⟩
  · intro l z hz
    obtain ⟨D,hD,hmem,himp,C,hC⟩ := (star_passing F).2 l.val l.property z hz
    let E := liftedRequests F D
    have he : Impossible F (underlyingRequests F E) := by
      rw [lifted_underlying F hD]
      exact himp
    refine ⟨E,hmem,(failure_transversal_iff F E).mpr he,C,?_⟩
    intro k hk hne
    exact hC k.val hk (fun h => hne (Subtype.ext h))

theorem lower_request_target_iff [Finite V] (F : SimpleGraph V)
    [Fintype (StarLabel F)] (hV : Nonempty V) (X : Set V) :
    RequestConditions F X (failureBlock F) (fun l : StarLabel F => l.val) ↔
      Qualifies F X := by
  constructor
  · intro h
    obtain ⟨C,D,hD,hC⟩ := h.target
    refine ⟨underlyingRequests F D,underlying_subset_star F D,
      (failure_transversal_iff F D).mp hD,C,?_⟩
    rintro Q ⟨l,hl,he⟩
    exact he ▸ hC l hl
  · exact lower_request_conditions F hV X

end DoubleCritical.FixedPointRequests
