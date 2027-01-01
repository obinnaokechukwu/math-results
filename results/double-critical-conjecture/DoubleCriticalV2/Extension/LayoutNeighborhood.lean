module

public import DoubleCriticalV2.Cube.TargetCellLayout
public import DoubleCriticalV2.Extension.DirectNeighborhood

@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.Cube

universe u v z f g

/-- Invert the injective bit-slot assignment only on its actual image. -/
noncomputable def slotCoordinate {n : ℕ} {I : Type f} (slot : Fin n ↪ I) (i : I) :
    Option (Fin n) := by
  classical
  exact if h : ∃ k,slot k=i then some (Classical.choose h) else none

theorem slotCoordinate_some {n : ℕ} {I : Type f} (slot : Fin n ↪ I) (i : I)
    (k : Fin n) : slotCoordinate slot i=some k ↔ slot k=i := by
  classical
  unfold slotCoordinate
  by_cases h : ∃ j,slot j=i
  · rw [dite_eq_left h]
    constructor
    · intro he
      exact (congrArg slot (Option.some.inj he)).symm.trans (Classical.choose_spec h)
    · intro he
      exact congrArg some (slot.injective ((Classical.choose_spec h).trans he.symm))
  · rw [dite_eq_right h]
    constructor
    · intro he
      cases he
    · intro he
      exact (h ⟨k,he⟩).elim

theorem slotCoordinate_none {n : ℕ} {I : Type f} (slot : Fin n ↪ I) (i : I) :
    slotCoordinate slot i=none ↔ ∀ k,slot k≠i := by
  classical
  unfold slotCoordinate
  by_cases h : ∃ k,slot k=i
  · rw [dite_eq_left h]
    constructor
    · intro he
      cases he
    · intro he
      obtain ⟨k,hk⟩ := h
      exact (he k hk).elim
  · rw [dite_eq_right h]
    exact ⟨fun _ k hk => h ⟨k,hk⟩,fun _ => rfl⟩

noncomputable def targetBits {n : ℕ} {I : Type f} {T : Type z}
    (slot : Fin n ↪ I) (factor : T→I) : T→Option (Fin n) :=
  fun t => slotCoordinate slot (factor t)

namespace TargetLayout

variable {n : ℕ} {I : Type f} {V : I→Type g} {T : Type z}
variable {J : T→Type u} {L : T→Type v} {B : ∀ t,J t→Finset (L t)}
variable (slot : Fin n ↪ I) (factor : T→I)
variable (D : TargetLayout B (targetBits slot factor))
variable (Q : ∀ t,L t→Set (V (factor t)))

/-- Actual neighborhood request of a target box; a leftover point has no
request factor. The label is its particular local occurrence's label. -/
def directTarget : D.Occurrence→DirectTarget V
  | Sum.inl a => some ⟨factor a.1,Q a.1 ((D.placed a.1).label a.2)⟩
  | Sum.inr _ => none

theorem directTarget_free :
    DirectTargetFree slot D.box (D.directTarget slot factor Q) := by
  intro a i U ha k hk
  rcases a with a|x
  · have he : (⟨factor a.1,Q a.1 ((D.placed a.1).label a.2)⟩ :
      Σ j,Set (V j)) = ⟨i,U⟩ := Option.some.inj ha
    have hs : factor a.1=i := congrArg Sigma.fst he
    have hbit : targetBits slot factor a.1=some k :=
      (slotCoordinate_some slot (factor a.1) k).mpr (hk.trans hs.symm)
    exact D.designated_free a.1 a.2 k hbit
  · cases ha

variable (β : ∀ k,V (slot k)→Bool)

noncomputable def neighborhood : D.Occurrence→Set (Σ i,V i) :=
  directNeighbors slot β D.box (D.directTarget slot factor Q)

theorem target_neighborhood_iff (t : T) (a : (D.placed t).A) (x : V (factor t)) :
    (⟨factor t,x⟩ : Σ i,V i) ∈ D.neighborhood slot factor Q β (Sum.inl ⟨t,a⟩) ↔
      x∉Q t ((D.placed t).label a) :=
  direct_target_mem_iff slot β D.box (D.directTarget slot factor Q)
    (D.directTarget_free slot factor Q) (Sum.inl ⟨t,a⟩) (factor t)
    (Q t ((D.placed t).label a)) rfl x

theorem target_nonTarget {t : T} (a : (D.placed t).A) (i : I) (hne : factor t≠i) :
    ∀ q : (Σ k,Set (V k)), D.directTarget slot factor Q (Sum.inl ⟨t,a⟩)=some q →
      q.1≠i := by
  intro q h
  have he : (⟨factor t,Q t ((D.placed t).label a)⟩ : Σ k,Set (V k))=q :=
    Option.some.inj h
  subst q
  exact hne

theorem leftover_nonTarget (x : {w : Word n // D.schedule.outside w}) (i : I) :
    ∀ q : (Σ k,Set (V k)), D.directTarget slot factor Q (Sum.inr x)=some q →
      q.1≠i := by
  intro q h
  cases h

/-- All compatible non-target factors supply neighbors: in bit factors
the chosen bit-part meets every relevant class, and in other factors
the whole carrier is contained. This formulation is by actual factor
index, avoiding a choice of inverse slot on unused factors. -/
theorem active_nonTarget_mem (a : D.Occurrence) (w : Word n)
    (hm : Matches (D.box a) w) (i : I) (x : V i)
    (hn : ∀ q : (Σ k,Set (V k)), D.directTarget slot factor Q a=some q → q.1≠i)
    (hbit : ∀ k (e : slot k=i), β k (e.symm ▸ x)=w k) :
    (⟨i,x⟩ : Σ k,V k)∈D.neighborhood slot factor Q β a := by
  classical
  by_cases h : ∃ k,slot k=i
  · obtain ⟨k,e⟩ := h
    subst i
    exact direct_active_bit_adjacent slot β D.box (D.directTarget slot factor Q)
      a k w hm hn x (hbit k rfl)
  · exact direct_nontarget_unused_mem slot β D.box (D.directTarget slot factor Q)
      a i hn (fun k he => h ⟨k,he⟩) x

theorem inactive_bit_nonNeighbor (a : D.Occurrence) (k : Fin n)
    (w : Word n) (u : Bool) (hfix : D.box a k=some u) (hne : w k≠u)
    (x : V (slot k)) (hx : β k x=w k) :
    (⟨slot k,x⟩ : Σ i,V i)∉D.neighborhood slot factor Q β a :=
  direct_inactive_bit_avoids slot β D.box (D.directTarget slot factor Q)
    a k u (w k) hfix hne hx

/-- An actual new-old adjacency in a designated factor makes the bit
of the old neighbor an allowed prescription for that actual box. -/
theorem neighbor_allows_bit (a : D.Occurrence) (k : Fin n) (x : V (slot k))
    (hx : (⟨slot k,x⟩ : Σ i,V i)∈D.neighborhood slot factor Q β a) :
    AllowsPrescription (D.box a) (some (k,β k x)) := by
  intro b hb
  have h := hx.2 k rfl
  change D.box a k=none ∨ D.box a k=some (β k x) at h
  rw [hb] at h
  rcases h with h|h
  · cases h
  · exact (Option.some.inj h).symm

/-- Every target occurrence has a neighbor in the complement of its
proper request; every leftover word has a neighbor in its bit-part.
The latter only uses one designated bit factor. -/
theorem neighborhood_nonempty (hn : 0<n)
    (hproper : ∀ t l,(Q t l)ᶜ.Nonempty)
    (hbit : ∀ k (b : Bool),∃ x : V (slot k),β k x=b)
    (a : D.Occurrence) : (D.neighborhood slot factor Q β a).Nonempty := by
  rcases a with a|w
  · obtain ⟨x,hx⟩ := hproper a.1 ((D.placed a.1).label a.2)
    exact ⟨⟨factor a.1,x⟩,(D.target_neighborhood_iff slot factor Q β a.1 a.2 x).mpr hx⟩
  · let k : Fin n := ⟨0,hn⟩
    obtain ⟨x,hx⟩ := hbit k (w.val k)
    have hm : Matches (D.box (Sum.inr w)) w.val := (matches_point_iff w.val w.val).mpr rfl
    exact ⟨⟨slot k,x⟩,direct_active_bit_adjacent slot β D.box
      (D.directTarget slot factor Q) (Sum.inr w) k w.val hm
      (D.leftover_nonTarget slot factor Q w (slot k)) x hx⟩

/-- Active global occurrences in a chosen target cell really are local
occurrences of that target, with no other parent active. -/
theorem active_target_occurrence (t : T) (w : Word n)
    (hw : Matches (D.schedule.reservedCell t) w)
    (a : D.Occurrence) (ha : Matches (D.box a) w) :
    ∃ b : (D.placed t).A,a=Sum.inl ⟨t,b⟩ := by
  have he := D.active_parent_unique (Sum.inl t) w hw a ha
  rcases a with a|x
  · rcases a with ⟨s,b⟩
    have hs : s=t := Sum.inl.inj he
    subst s
    exact ⟨b,rfl⟩
  · cases he

/-- For an inactive occurrence and a word in the selected target cell,
there is a mismatching coordinate whose factor is not the target factor.
This is the exact hypothesis needed to use another factor's bit class. -/
theorem inactive_target_other_factor (t : T) (w : Word n)
    (hw : Matches (D.schedule.reservedCell t) w)
    (a : D.Occurrence) (ha : ¬ Matches (D.box a) w) :
    ∃ k b,D.box a k=some b ∧ w k≠b ∧ slot k≠factor t := by
  obtain ⟨k,b,hb,hne,haway⟩ := D.inactive_target_disagreement t w hw a ha
  refine ⟨k,b,hb,hne,?_⟩
  intro he
  exact haway k ((slotCoordinate_some slot (factor t) k).mpr he) rfl

end TargetLayout
end DoubleCritical.V2
