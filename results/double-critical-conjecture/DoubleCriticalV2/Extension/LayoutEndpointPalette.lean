module

public import DoubleCriticalV2.Extension.LayoutTargetPalette

/-! Actual incident-edge colorings of the revised target-cell
extension. The deleted old vertex is the literal sigma singleton.
An allowed designated bit is carried by the actual isolated word;
the selected target factor keeps its own incidence optimum. -/
@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.Cube
open DoubleCritical.ProductIsolation

theorem sigma_mk_cast_back {I : Type*} {V : I→Type*}
    {i j : I} (e : i=j) (x : V j) :
    (⟨i,e.symm ▸ x⟩ : Σ k,V k)=⟨j,x⟩ := by
  subst j
  rfl

/-- The optional prescribed physical bit of the actual old endpoint.
There is no prescription when the endpoint lies in a nondesignated
factor. The slot inverse is defined only on the true injective image. -/
noncomputable def endpointPrescription {I : Type*} {V : I→Type*} {n : ℕ}
    (slot : Fin n↪I) (β : ∀ k,V (slot k)→Bool)
    (z : Σ i,V i) : Option (Fin n × Bool) :=
  match h : slotCoordinate slot z.1 with
  | none => none
  | some k => some (k,β k (((slotCoordinate_some slot z.1 k).mp h).symm ▸ z.2))

theorem endpointPrescription_on {I : Type*} {V : I→Type*} {n : ℕ}
    (slot : Fin n↪I) (β : ∀ k,V (slot k)→Bool)
    (z : Σ i,V i) (k : Fin n) (e : slot k=z.1) :
    endpointPrescription slot β z=some (k,β k (e.symm ▸ z.2)) := by
  have h := (slotCoordinate_some slot z.1 k).mpr e
  unfold endpointPrescription
  split
  · rename_i hn
    have bad : some k = none := h.symm.trans hn
    cases bad
  · rename_i k' hs
    have hk : k'=k := Option.some.inj (hs.symm.trans h)
    subst k'
    rfl

theorem endpointPrescription_none {I : Type*} {V : I→Type*} {n : ℕ}
    (slot : Fin n↪I) (β : ∀ k,V (slot k)→Bool)
    (z : Σ i,V i) (h : slotCoordinate slot z.1=none) :
    endpointPrescription slot β z=none := by
  unfold endpointPrescription
  split
  · rfl
  · rename_i k hs
    have bad : none = some k := h.symm.trans hs
    cases bad

theorem endpointPrescription_meets_bit {I : Type*} {V : I→Type*} {n : ℕ}
    (slot : Fin n↪I) (β : ∀ k,V (slot k)→Bool)
    (z : Σ i,V i) (w : Word n)
    (hw : MeetsPrescription w (endpointPrescription slot β z))
    (k : Fin n) (e : z.1=slot k) :
    β k (e ▸ z.2)=w k := by
  rw [endpointPrescription_on slot β z k e.symm] at hw
  exact hw.symm

namespace TargetLayout

variable {n : ℕ} {I : Type*} {V : I→Type*} {T : Type*}
variable {J : T→Type*} {L : T→Type*} {B : ∀ t,J t→Finset (L t)}
variable (slot : Fin n↪I) (factor : T→I)
variable (D : TargetLayout B (targetBits slot factor))
variable (Q : ∀ t,L t→Set (V (factor t)))
variable (F : ∀ i,SimpleGraph (V i)) (X : ∀ t,Set (V (factor t)))
variable (β : ∀ k,V (slot k)→Bool)

theorem neighbor_allows_endpoint_prescription
    (a : D.Occurrence) (z : Σ i,V i)
    (hz : z∈D.neighborhood slot factor Q β a) :
    AllowsPrescription (D.box a) (endpointPrescription slot β z) := by
  cases h : slotCoordinate slot z.1 with
  | none =>
    rw [endpointPrescription_none slot β z h]
    trivial
  | some k =>
    have e := (slotCoordinate_some slot z.1 k).mp h
    have he : (⟨slot k,e.symm ▸ z.2⟩ : Σ i,V i)=z :=
      sigma_mk_cast_back e z.2
    have hz' : (⟨slot k,e.symm ▸ z.2⟩ : Σ i,V i)∈D.neighborhood slot factor Q β a := by
      rw [he]
      exact hz
    rw [endpointPrescription_on slot β z k e]
    exact D.neighbor_allows_bit slot factor Q β a k (e.symm ▸ z.2) hz'

variable [∀ i,Finite (V i)]

/-- Obtain the exact selected target local incidence optimum on the
actual endpoint-deleted fibre. If it is the endpoint's own factor,
use actual adjacency outside the request; otherwise use the intact
incidence supply derived by restoring one proper-request vertex. -/
theorem target_endpoint_local_supply
    (hF : ∀ i,VertexCritical (F i))
    (hReq : ∀ t,RequestConditions (F (factor t)) (X t) (B t) (Q t))
    (t : T) (a : (D.placed t).A) (z : Σ i,V i)
    (hz : z∈D.neighborhood slot factor Q β (Sum.inl ⟨t,a⟩)) :
    ∃ U : Set (L t),(D.placed t).label a∈U ∧ Transversal (B t) U ∧
      ∃ C : (deleteVertices (F (factor t))
          (sigmaFibre ({z}:Set (Σ i,V i)) (factor t))).Coloring
        (Fin (chi (deleteVertices (F (factor t))
          (sigmaFibre ({z}:Set (Σ i,V i)) (factor t))))),
        ∀ l∈U,l≠(D.placed t).label a → ServedAfterDeletion C (Q t l) := by
  classical
  rcases z with ⟨j,x⟩
  by_cases e : j=factor t
  · subst j
    have hx := (D.target_neighborhood_iff slot factor Q β t a x).mp hz
    rw [sigmaFibre_singleton_same]
    exact (hReq t).incidences ((D.placed t).label a) x hx
  · rw [sigmaFibre_singleton_other j (factor t) x (fun he => e he.symm)]
    exact intact_request_incidence (hF (factor t)) (hReq t) ((D.placed t).label a)

/-- A deleted target occurrence, and its actual old neighbor. The
layout private word isolates the exact occurrence (not just a label).
All surviving active requests are served by the selected target
optimum; every inactive occurrence has another factor's bit class. -/
theorem target_endpoint_palette
    (hF : ∀ i,VertexCritical (F i))
    (hbit : ∀ k,BitProperty (F (slot k)) (β k))
    (hReq : ∀ t,RequestConditions (F (factor t)) (X t) (B t) (Q t))
    (t : T) (a : (D.placed t).A) (z : Σ i,V i)
    (hz : z∈D.neighborhood slot factor Q β (Sum.inl ⟨t,a⟩)) :
    let Y := sigmaFibre ({z}:Set (Σ i,V i))
    ∃ C : ∀ i,(deleteVertices (F i) (Y i)).Coloring
        (Fin (chi (deleteVertices (F i) (Y i)))),
      ∀ b : ({(Sum.inl ⟨t,a⟩ : D.Occurrence)}ᶜ : Set D.Occurrence),
        RetainedAvoidance F (D.neighborhood slot factor Q β) Y C b.val := by
  classical
  let Y := sigmaFibre ({z}:Set (Σ i,V i))
  obtain ⟨U,ha,hU,Ct,hCt⟩ :=
    D.target_endpoint_local_supply slot factor Q F X β hF hReq t a z hz
  let p := endpointPrescription slot β z
  have hp : AllowsPrescription (D.box (Sum.inl ⟨t,a⟩)) p :=
    D.neighbor_allows_endpoint_prescription slot factor Q β (Sum.inl ⟨t,a⟩) z hz
  obtain ⟨w,hw,hm,hmeet,hu,hpriv,_⟩ := D.isolated_word t a U p hU ha hp
  have hs (k : Fin n) (_ : slot k≠factor t) :
      ∃ C : (deleteVertices (F (slot k)) (Y (slot k))).Coloring
          (Fin (chi (deleteVertices (F (slot k)) (Y (slot k))))),
        ServedAfterDeletion C (bitNeighborhood (β k) (w k)) :=
    singleton_bit_palette (slot k) (β k) (hbit k) z (w k)
      (fun e => endpointPrescription_meets_bit slot β z w hmeet k e)
  obtain ⟨C,hC,hbits⟩ := choose_bit_palettes_except F slot β Y w (factor t) Ct hs
  refine ⟨C,?_⟩
  intro b
  by_cases hb : Matches (D.box b.val) w
  · obtain ⟨a',he⟩ := D.active_target_occurrence slot factor t w hw b.val hb
    have hm' : Matches (D.box (Sum.inl ⟨t,a'⟩)) w := by rwa [he] at hb
    have hl : (D.placed t).label a'∈U := hu ⟨a',rfl,hm'⟩
    have hn : (D.placed t).label a'≠(D.placed t).label a := by
      intro h
      have h' := hpriv a' hm' h
      apply b.property
      exact Set.mem_singleton_iff.mpr
        (he.trans (congrArg (fun o => (Sum.inl ⟨t,o⟩ : D.Occurrence)) h'))
    have hclass : ServedAfterDeletion (C (factor t)) (Q t ((D.placed t).label a')) := by
      rw [hC]
      exact hCt _ hl hn
    rw [he]
    exact retained_target_class F slot β D.box (D.directTarget slot factor Q)
      (D.directTarget_free slot factor Q) Y C (Sum.inl ⟨t,a'⟩)
      (factor t) (Q t ((D.placed t).label a')) rfl hclass
  · obtain ⟨k,u,hfix,hne,haway⟩ :=
      D.inactive_target_other_factor slot factor t w hw b.val hb
    exact retained_inactive_bit_class F slot β D.box (D.directTarget slot factor Q)
      Y C b.val k w u hfix hne (hbits k haway)

/-- A deleted leftover point, and its actual old neighbor. By the
unique parent partition the leftover is its own only active occurrence.
Every surviving addition has an actual disagreeing bit class. -/
theorem leftover_endpoint_palette
    (hbit : ∀ k,BitProperty (F (slot k)) (β k))
    (a : {w : Word n // D.schedule.outside w}) (z : Σ i,V i)
    (hz : z∈D.neighborhood slot factor Q β (Sum.inr a)) :
    let Y := sigmaFibre ({z}:Set (Σ i,V i))
    ∃ C : ∀ i,(deleteVertices (F i) (Y i)).Coloring
        (Fin (chi (deleteVertices (F i) (Y i)))),
      ∀ b : ({(Sum.inr a : D.Occurrence)}ᶜ : Set D.Occurrence),
        RetainedAvoidance F (D.neighborhood slot factor Q β) Y C b.val := by
  classical
  let Y := sigmaFibre ({z}:Set (Σ i,V i))
  let p := endpointPrescription slot β z
  have hp : AllowsPrescription (D.box (Sum.inr a)) p :=
    D.neighbor_allows_endpoint_prescription slot factor Q β (Sum.inr a) z hz
  obtain ⟨_,hmeet,hunique⟩ := D.leftover_word a p hp
  have hs (k : Fin n) :
      ∃ C : (deleteVertices (F (slot k)) (Y (slot k))).Coloring
          (Fin (chi (deleteVertices (F (slot k)) (Y (slot k))))),
        ServedAfterDeletion C (bitNeighborhood (β k) (a.val k)) :=
    singleton_bit_palette (slot k) (β k) (hbit k) z (a.val k)
      (fun e => endpointPrescription_meets_bit slot β z a.val hmeet k e)
  obtain ⟨C,hC⟩ := choose_bit_palettes F slot β Y a.val hs
  refine ⟨C,?_⟩
  intro b
  have hb : ¬ Matches (D.box b.val) a.val :=
    fun h => b.property (Set.mem_singleton_iff.mpr (hunique b.val h))
  obtain ⟨k,u,hfix,hne⟩ := D.inactive_disagreement b.val a.val hb
  exact retained_inactive_bit_class F slot β D.box (D.directTarget slot factor Q)
    Y C b.val k a.val u hfix hne (hC k)

end TargetLayout

end DoubleCritical.V2
