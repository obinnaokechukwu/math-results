module

public import DoubleCritical.RequestFamilyDeletion
public import DoubleCritical.Criticality
public import DoubleCritical.Relabel
import Lean.Elab.Tactic.Omega

/-! Proposition 9.2 request-family criterion: construction from the three
literal conditions, and extraction from a displayed stable partition. -/
@[expose] public section
namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}

/-- A family of distinct proper requests, at least two, with the exact
three properties in Proposition 9.2. Nonempty classes are expressed
by the canonical Served and ServedAfterDeletion predicates. -/
structure RequestFamily92 (F : SimpleGraph V) (Q : A→Set V) : Prop where
  two : ∃ a b : A, a ≠ b
  distinct : Function.Injective Q
  proper : ∀ a : A, Q a ≠ Set.univ
  obstruction : ∀ C : F.Coloring (Fin (chi F)), ¬ (∀ a : A, Served C (Q a))
  incidence : ∀ a : A, ∀ z : V, z ∉ Q a →
    ∃ C : (deleteVertices F {z}).Coloring (Fin (chi (deleteVertices F {z}))),
      ∀ b : A, b ≠ a → ServedAfterDeletion C (Q b)
  oldEdge : ∀ x y : V, F.Adj x y → loss F {x,y}=1 →
    ∃ C : (deleteVertices F {x,y}).Coloring (Fin (chi (deleteVertices F {x,y}))),
      ∀ a : A, ServedAfterDeletion C (Q a)

theorem request_proper_neighbor (Q : A→Set V) (hQ : ∀ a, Q a ≠ Set.univ) (a : A) :
    ((Q a)ᶜ).Nonempty := by
  classical
  by_contra h
  apply hQ a
  ext z
  constructor
  · intro _
    trivial
  · intro _
    by_contra hz
    exact h ⟨z,hz⟩

theorem request_family_extra_color [Finite V] [Finite A]
    (F : SimpleGraph V) (Q : A→Set V) (h : RequestFamily92 F Q) :
    chi (extensionGraph F (fun a => (Q a)ᶜ)) = chi F+1 := by
  classical
  apply extension_chi_eq_of_blocking
  intro C
  by_contra hn
  apply h.obstruction C
  intro a
  by_contra hs
  apply hn
  refine ⟨a,(blocked_iff_not_served C (fun a => (Q a)ᶜ) a).mpr ?_⟩
  exact Eq.mpr (congrArg (fun S : Set V => ¬ Served C S) (show ((Q a)ᶜ : Set V)ᶜ = Q a from compl_compl (Q a))) hs

theorem request_family_connected [Finite V]
    (F : SimpleGraph V) (Q : A→Set V) (hF : VertexCritical F)
    (hproper : ∀ a, Q a ≠ Set.univ) :
    (extensionGraph F (fun a => (Q a)ᶜ)).Connected := by
  let G := extensionGraph F (fun a => (Q a)ᶜ)
  obtain ⟨x⟩ := hF.1
  have hc := vertexCritical_connected F hF
  let f : F →g G := ⟨Sum.inl,fun h => h⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inl x,?_⟩
  intro z
  cases z with
  | inl y => exact (hc x y).map f
  | inr a =>
    obtain ⟨y,hy⟩ := request_proper_neighbor Q hproper a
    exact ((hc x y).map f).trans (show G.Adj (Sum.inl y) (Sum.inr a) from hy).reachable

theorem request_family_double_critical [Finite V] [Finite A]
    (F : SimpleGraph V) (Q : A→Set V) (hF : VertexCritical F)
    (h : RequestFamily92 F Q) :
    IsDoubleCritical (extensionGraph F (fun a => (Q a)ᶜ)) ∧
      extensionGraph F (fun a => (Q a)ᶜ) ≠ ⊤ ∧
      chi (extensionGraph F (fun a => (Q a)ᶜ)) = chi F+1 := by
  classical
  have : Finite (V ⊕ A) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite A
    infer_instance
  let G := extensionGraph F (fun a => (Q a)ᶜ)
  have hchi : chi G = chi F+1 := request_family_extra_color F Q h
  have hpair (a : A) (z : V) (hz : z ∉ Q a) :
      chi (deleteVertices G {Sum.inr a,Sum.inl z})+2 = chi G := by
    have he := (request_deletion_chi_eq_iff F Q {z} {a}).mpr (by
      obtain ⟨C,hC⟩ := h.incidence a z hz
      exact ⟨C,fun b hb => hC b (fun he => hb (Set.mem_singleton_iff.mpr he))⟩)
    rw [request_delete_cross_set,he,hchi]
    have hc := hF.2 z
    omega
  refine ⟨⟨request_family_connected F Q hF h.proper,?_⟩,?_,hchi⟩
  · intro x y hadj
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hf : F.Adj x y := hadj
        have hlow := chi_delete_pair_bound G (Sum.inl x) (Sum.inl y)
        have hB := loss_add_deleted_chi F ({x,y} : Set V)
        have hFbound := chi_delete_pair_bound F x y
        have hm : ({x,y} : Set V)ᶜ ⊆ ({x} : Set V)ᶜ := by
          intro z hz hz'
          exact hz (Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp hz')))
        have hu := chi_induce_mono F hm
        change chi (deleteVertices F {x,y}) ≤ chi (deleteVertices F {x}) at hu
        have hx := hF.2 x
        rw [request_delete_old_set] at hlow ⊢
        by_cases hl : loss F {x,y}=1
        · have he := (request_deletion_chi_eq_iff F Q {x,y} ∅).mpr (by
            obtain ⟨C,hC⟩ := h.oldEdge x y hf hl
            exact ⟨C,fun a _ => hC a⟩)
          rw [he,hchi]
          omega
        · have hupper := request_deletion_chi_le_succ F Q {x,y} ∅
          change chi (deleteVertices G (joinVertexSet {x,y} (∅ : Set A))) ≤ chi (deleteVertices F {x,y})+1 at hupper
          change chi (deleteVertices G (joinVertexSet {x,y} (∅ : Set A)))+2 = chi G
          omega
      | inr a =>
        have hh := hpair a x hadj
        rw [Set.pair_comm]
        exact hh
    | inr a =>
      cases y with
      | inl z => exact hpair a z hadj
      | inr b => exact hadj.elim
  · intro htop
    obtain ⟨a,b,hab⟩ := h.two
    have hadj : G.Adj (Sum.inr a) (Sum.inr b) := by
      rw [show G=⊤ from htop,SimpleGraph.top_adj]
      exact fun he => hab (Sum.inr.inj he)
    exact hadj

end DoubleCritical
