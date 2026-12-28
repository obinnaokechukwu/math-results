module

public import DoubleCritical.ProductEndpoint
public import DoubleCritical.StableExtensionSaturation
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace DoubleCritical.FixedPointRequests
open ProductIsolation

variable {V U A : Type*}

def Impossible (F : SimpleGraph V) (D : Set (Set V)) : Prop :=
  ∀ C : F.Coloring (Fin (chi F)), ∃ Q ∈ D, ¬ Served C Q

def Passing (F : SimpleGraph V) (Γ : Set (Set V)) : Prop :=
  (∀ Q ∈ Γ, Qᶜ.Nonempty) ∧
  ∀ Q ∈ Γ, ∀ z : V, z ∉ Q →
    ∃ D : Set (Set V), D ⊆ Γ ∧ Q ∈ D ∧ Impossible F D ∧
      ∃ C : (deleteVertices F {z}).Coloring (Fin (chi (deleteVertices F {z}))),
        ∀ R ∈ D, R ≠ Q → ServedAfterDeletion C R

def round (F : SimpleGraph V) (Γ : Set (Set V)) : Set (Set V) :=
  {Q | Q ∈ Γ ∧ ∀ z : V, z ∉ Q →
    ∃ D : Set (Set V), D ⊆ Γ ∧ Q ∈ D ∧ Impossible F D ∧
      ∃ C : (deleteVertices F {z}).Coloring (Fin (chi (deleteVertices F {z}))),
        ∀ R ∈ D, R ≠ Q → ServedAfterDeletion C R}

def AllProper : Set (Set V) := {Q | Qᶜ.Nonempty}

def LambdaStar (F : SimpleGraph V) : Set (Set V) :=
  {Q | ∃ Γ : Set (Set V), Passing F Γ ∧ Q ∈ Γ}

def Qualifies (F : SimpleGraph V) (X : Set V) : Prop :=
  ∃ D : Set (Set V), D ⊆ LambdaStar F ∧ Impossible F D ∧
    ∃ C : (deleteVertices F X).Coloring (Fin (chi (deleteVertices F X))),
      ∀ Q ∈ D, ServedAfterDeletion C Q

noncomputable def epsilon (F : SimpleGraph V) (X : Set V) : ℕ :=
  by classical exact if Qualifies F X then 1 else 0

theorem impossible_mono (F : SimpleGraph V) {D E : Set (Set V)}
    (h : D ⊆ E) (hD : Impossible F D) : Impossible F E := by
  intro C
  obtain ⟨Q,hQ,hn⟩ := hD C
  exact ⟨Q,h hQ,hn⟩

theorem round_subset (F : SimpleGraph V) (Γ : Set (Set V)) :
    round F Γ ⊆ Γ := by
  intro Q hQ
  exact hQ.1

theorem round_mono (F : SimpleGraph V) {Γ Δ : Set (Set V)}
    (h : Γ ⊆ Δ) : round F Γ ⊆ round F Δ := by
  intro Q hQ
  refine ⟨h hQ.1, ?_⟩
  intro z hz
  obtain ⟨D,hD,hmem,himp,C,hC⟩ := hQ.2 z hz
  exact ⟨D,fun R hR => h (hD hR),hmem,himp,C,hC⟩

theorem passing_subset_star (F : SimpleGraph V) {Γ : Set (Set V)}
    (h : Passing F Γ) : Γ ⊆ LambdaStar F := by
  intro Q hQ
  exact ⟨Γ,h,hQ⟩

theorem star_passing (F : SimpleGraph V) : Passing F (LambdaStar F) := by
  constructor
  · intro Q hQ
    obtain ⟨Γ,hΓ,hmem⟩ := hQ
    exact hΓ.1 Q hmem
  · intro Q hQ z hz
    obtain ⟨Γ,hΓ,hmem⟩ := hQ
    obtain ⟨D,hD,hQ',himp,C,hC⟩ := hΓ.2 Q hmem z hz
    exact ⟨D,fun R hR => ⟨Γ,hΓ,hD hR⟩,hQ',himp,C,hC⟩

theorem star_fixed (F : SimpleGraph V) : round F (LambdaStar F) = LambdaStar F := by
  apply Set.Subset.antisymm (round_subset F _)
  intro Q hQ
  exact ⟨hQ,(star_passing F).2 Q hQ⟩

theorem empty_request_in_star [Finite V] (F : SimpleGraph V) (hV : Nonempty V) :
    (∅ : Set V) ∈ LambdaStar F := by
  classical
  let Γ : Set (Set V) := {∅}
  have hΓ : Passing F Γ := by
    constructor
    · intro Q hQ
      have he : Q = ∅ := hQ
      subst Q
      obtain ⟨v⟩ := hV
      exact ⟨v,by simp⟩
    · intro Q hQ z hz
      have he : Q = ∅ := hQ
      subst Q
      obtain ⟨C⟩ := colorable_chi (deleteVertices F {z})
      refine ⟨Γ,fun _ h => h,by rfl,?_,C,?_⟩
      · intro D
        exact ⟨∅,by rfl,not_served_empty D⟩
      · intro R hR hne
        exact False.elim (hne (show R = ∅ from hR))
  exact ⟨Γ,hΓ,by rfl⟩

def iter (F : SimpleGraph V) : ℕ → Set (Set V)
  | 0 => AllProper
  | n+1 => round F (iter F n)

theorem star_subset_rounds (F : SimpleGraph V) (n : ℕ) :
    LambdaStar F ⊆ iter F n := by
  induction n with
  | zero =>
    intro Q hQ
    exact (star_passing F).1 Q hQ
  | succ n ih =>
    rw [← star_fixed F]
    exact round_mono F ih

theorem rounds_proper (F : SimpleGraph V) (n : ℕ) : iter F n ⊆ AllProper := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun _ h => ih (round_subset F _ h)

theorem stable_round_eq_star (F : SimpleGraph V) (n : ℕ)
    (h : round F (iter F n) = iter F n) : iter F n = LambdaStar F := by
  have hp : Passing F (iter F n) := by
    refine ⟨fun Q hQ => rounds_proper F n hQ,?_⟩
    intro Q hQ
    have h' : Q ∈ round F (iter F n) := by rw [h]; exact hQ
    exact h'.2
  exact Set.Subset.antisymm (passing_subset_star F hp) (star_subset_rounds F n)

def requestF (N : A → Set (V ⊕ U)) (a : A) : Set V :=
  {x | Sum.inl x ∉ N a}

def requestU (N : A → Set (V ⊕ U)) (a : A) : Set U :=
  {x | Sum.inr x ∉ N a}

def properRequests (N : A → Set (V ⊕ U)) : Set (Set V) :=
  {Q | Qᶜ.Nonempty ∧ ∃ a : A, Q = requestF N a}

def blockedUFamily (G : SimpleGraph U) (N : A → Set (V ⊕ U))
    (C : G.Coloring (Fin (chi G))) : Set (Set V) :=
  {Q | Qᶜ.Nonempty ∧ ∃ a : A, Q = requestF N a ∧ ¬ Served C (requestU N a)}

theorem fixed_U_family_subset (G : SimpleGraph U) (N : A → Set (V ⊕ U))
    (C : G.Coloring (Fin (chi G))) : blockedUFamily G N C ⊆ properRequests N := by
  rintro Q ⟨hp,a,hq,_⟩
  exact ⟨hp,a,hq⟩

theorem fixed_U_family_impossible [Finite V] [Finite U] [Finite A]
    (F : SimpleGraph V) (G : SimpleGraph U) (N : A → Set (V ⊕ U))
    (hV : Nonempty V) (hextra : chi (extensionGraph (join F G) N) = chi (join F G)+1)
    (CU : G.Coloring (Fin (chi G))) : Impossible F (blockedUFamily G N CU) := by
  classical
  intro CF
  by_contra hNo
  have hsv : ∀ Q ∈ blockedUFamily G N CU, Served CF Q := by
    intro Q hQ
    by_contra hn
    exact hNo ⟨Q,hQ,hn⟩
  let K := Fin (chi F) ⊕ Fin (chi G)
  let old : (join F G).Coloring K := SimpleGraph.Coloring.mk
    (Sum.elim (fun x => Sum.inl (CF x)) (fun y => Sum.inr (CU y))) (by
      intro x y hadj he
      cases x <;> cases y
      · exact CF.valid hadj (Sum.inl.inj he)
      · cases he
      · cases he
      · exact CU.valid hadj (Sum.inr.inj he))
  have hav : ∀ a : A, ∃ c : K, ∀ z : V ⊕ U, z ∈ N a → old z ≠ c := by
    intro a
    by_cases hu : Served CU (requestU N a)
    · obtain ⟨y,hy⟩ := hu
      refine ⟨Sum.inr (CU y),?_⟩
      rintro (x|x) hx he
      · cases he
      · exact (hy x (Sum.inr.inj he)) hx
    · have hf : Served CF (requestF N a) := by
        by_cases hp : (requestF N a)ᶜ.Nonempty
        · exact hsv _ ⟨hp,a,rfl,hu⟩
        · obtain ⟨x⟩ := hV
          refine ⟨x,?_⟩
          intro y _
          by_contra hy
          exact hp ⟨y,hy⟩
      obtain ⟨x,hx⟩ := hf
      refine ⟨Sum.inl (CF x),?_⟩
      rintro (y|y) hy he
      · exact (hx y (Sum.inl.inj he)) hy
      · cases he
  choose c hc using hav
  let D : (extensionGraph (join F G) N).Coloring K :=
    SimpleGraph.Coloring.mk (Sum.elim old c) (by
      intro x y hadj he
      cases x <;> cases y
      · exact old.valid hadj he
      · exact hc _ _ hadj he
      · exact hc _ _ hadj he.symm
      · exact hadj)
  have : Finite ((V ⊕ U) ⊕ A) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite U
    have := Fintype.ofFinite A
    infer_instance
  have hle := chi_le_of_coloring (extensionGraph (join F G) N) D
  simp only [K,Fintype.card_sum,Fintype.card_fin] at hle
  rw [hextra,chi_join] at hle
  omega

end DoubleCritical.FixedPointRequests
