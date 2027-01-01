module

public import DoubleCriticalV2.Extension.DirectNeighborhood
public import DoubleCriticalV2.Extension.SigmaJoinCritical

/-! The local color class witnesses used in revised §2.1.
These are literal retained classes after an arbitrary old-factor
deletion, and local blocking of an actual active added occurrence.
No assumption of a global extension coloring is used. -/
@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.Cube
open DoubleCritical.ProductIsolation

def RetainedAvoidance {I : Type*} {V : I→Type*} {A : Type*}
    (F : ∀ i,SimpleGraph (V i)) (N : A→Set (Σ i,V i))
    (X : ∀ i,Set (V i))
    (C : ∀ i,(deleteVertices (F i) (X i)).Coloring
      (Fin (chi (deleteVertices (F i) (X i))))) (a : A) : Prop :=
  ∃ i,∃ v : ((X i)ᶜ : Set (V i)),
    ∀ x : ((X i)ᶜ : Set (V i)), C i x=C i v →
      (⟨i,x.val⟩ : Σ j,V j) ∉ N a

theorem retained_inactive_bit_class {I : Type*} {V : I→Type*} {A : Type*} {n : ℕ}
    (F : ∀ i,SimpleGraph (V i)) (slot : Fin n ↪ I)
    (β : ∀ k,V (slot k)→Bool) (box : A→Cell n) (target : A→DirectTarget V)
    (X : ∀ i,Set (V i))
    (C : ∀ i,(deleteVertices (F i) (X i)).Coloring
      (Fin (chi (deleteVertices (F i) (X i)))))
    (a : A) (k : Fin n) (w : Word n) (u : Bool)
    (hfix : box a k=some u) (hne : w k≠u)
    (hs : ServedAfterDeletion (C (slot k)) (bitNeighborhood (β k) (w k))) :
    RetainedAvoidance F (directNeighbors slot β box target) X C a := by
  obtain ⟨v,hv⟩ := hs
  refine ⟨slot k,v,?_⟩
  intro x hx
  exact direct_inactive_bit_avoids slot β box target a k u (w k) hfix hne (hv x hx)

theorem retained_target_class {I : Type*} {V : I→Type*} {A : Type*} {n : ℕ}
    (F : ∀ i,SimpleGraph (V i)) (slot : Fin n ↪ I)
    (β : ∀ k,V (slot k)→Bool) (box : A→Cell n) (target : A→DirectTarget V)
    (hfree : DirectTargetFree slot box target)
    (X : ∀ i,Set (V i))
    (C : ∀ i,(deleteVertices (F i) (X i)).Coloring
      (Fin (chi (deleteVertices (F i) (X i)))))
    (a : A) (i : I) (Q : Set (V i)) (ht : target a=some ⟨i,Q⟩)
    (hs : ServedAfterDeletion (C i) Q) :
    RetainedAvoidance F (directNeighbors slot β box target) X C a := by
  obtain ⟨v,hv⟩ := hs
  refine ⟨i,v,?_⟩
  intro x hx hn
  exact (direct_target_mem_iff slot β box target hfree a i Q ht x.val).mp hn (hv x hx)

theorem intact_bit_palette_after_empty {V : Type*} [Finite V]
    {F : SimpleGraph V} {β : V→Bool} (hb : BitProperty F β) (b : Bool) :
    ∃ C : (deleteVertices F (∅:Set V)).Coloring
      (Fin (chi (deleteVertices F ∅))),
      ServedAfterDeletion C (bitNeighborhood β b) := by
  obtain ⟨C,hC⟩ := intact_bit_has_class hb b
  obtain ⟨D,hD⟩ := empty_deleted_optimum_served F C
  exact ⟨D,hD _ hC⟩

/-- The bit class supply after deleting one actual old endpoint:
the endpoint's own factor is the singleton-deleted case; every other
factor has exactly an empty deletion. -/
theorem singleton_bit_palette {I : Type*} {V : I→Type*}
    {F : ∀ i,SimpleGraph (V i)} (i : I) [Finite (V i)]
    (β : V i→Bool) (hb : BitProperty (F i) β)
    (z : Σ j,V j) (b : Bool)
    (hpres : ∀ e : z.1=i,β (e ▸ z.2)=b) :
    ∃ C : (deleteVertices (F i) (sigmaFibre ({z}:Set (Σ j,V j)) i)).Coloring
      (Fin (chi (deleteVertices (F i) (sigmaFibre ({z}:Set (Σ j,V j)) i)))),
      ServedAfterDeletion C (bitNeighborhood β b) := by
  rcases z with ⟨j,x⟩
  by_cases e : j=i
  · subst j
    rw [sigmaFibre_singleton_same]
    exact hb.2.2.2 b x (hpres rfl)
  · rw [sigmaFibre_singleton_other j i x (fun h => e h.symm)]
    exact intact_bit_palette_after_empty hb b

/-- Choose local optima at all factors, with a supplied class at every
designated slot. No homogeneity or assumption about a nondesignated
factor's colors is made. -/
theorem choose_bit_palettes {I : Type*} {V : I→Type*} {n : ℕ}
    [∀ i,Finite (V i)] (F : ∀ i,SimpleGraph (V i))
    (slot : Fin n↪I) (β : ∀ k,V (slot k)→Bool)
    (X : ∀ i,Set (V i)) (w : Word n)
    (hs : ∀ k, ∃ C : (deleteVertices (F (slot k)) (X (slot k))).Coloring
      (Fin (chi (deleteVertices (F (slot k)) (X (slot k))))),
        ServedAfterDeletion C (bitNeighborhood (β k) (w k))) :
    ∃ C : ∀ i,(deleteVertices (F i) (X i)).Coloring
        (Fin (chi (deleteVertices (F i) (X i)))),
      ∀ k, ServedAfterDeletion (C (slot k)) (bitNeighborhood (β k) (w k)) := by
  classical
  have supply (i : I) :
      ∃ C : (deleteVertices (F i) (X i)).Coloring
          (Fin (chi (deleteVertices (F i) (X i)))),
        ∀ k (e : slot k=i),
          ServedAfterDeletion C {x | β k (e.symm ▸ x)=w k} := by
    by_cases h : ∃ k,slot k=i
    · obtain ⟨k,e⟩ := h
      subst i
      obtain ⟨C,hC⟩ := hs k
      refine ⟨C,?_⟩
      intro j ej
      have h := slot.injective ej
      subst j
      exact hC
    · obtain ⟨C⟩ := colorable_chi (deleteVertices (F i) (X i))
      exact ⟨C,fun k e => (h ⟨k,e⟩).elim⟩
  choose C hC using supply
  exact ⟨C,fun k => hC (slot k) k rfl⟩

/-- The selected target factor keeps the specified local optimum.
Only designated slots outside that factor require a bit class.
This is the exact exception justified by inactive_target_disagreement,
not an assumption of extra bit supply in the target coloring. -/
theorem choose_bit_palettes_except {I : Type*} {V : I→Type*} {n : ℕ}
    [∀ i,Finite (V i)] (F : ∀ i,SimpleGraph (V i))
    (slot : Fin n↪I) (β : ∀ k,V (slot k)→Bool)
    (X : ∀ i,Set (V i)) (w : Word n) (i₀ : I)
    (C₀ : (deleteVertices (F i₀) (X i₀)).Coloring
      (Fin (chi (deleteVertices (F i₀) (X i₀)))))
    (hs : ∀ k,slot k≠i₀ →
      ∃ C : (deleteVertices (F (slot k)) (X (slot k))).Coloring
        (Fin (chi (deleteVertices (F (slot k)) (X (slot k))))),
          ServedAfterDeletion C (bitNeighborhood (β k) (w k))) :
    ∃ C : ∀ i,(deleteVertices (F i) (X i)).Coloring
        (Fin (chi (deleteVertices (F i) (X i)))),
      C i₀=C₀ ∧ ∀ k,slot k≠i₀ →
        ServedAfterDeletion (C (slot k)) (bitNeighborhood (β k) (w k)) := by
  classical
  have supply (i : I) :
      ∃ C : (deleteVertices (F i) (X i)).Coloring
          (Fin (chi (deleteVertices (F i) (X i)))),
        (∀ e : i=i₀, (e ▸ C :
          (deleteVertices (F i₀) (X i₀)).Coloring
            (Fin (chi (deleteVertices (F i₀) (X i₀)))))=C₀) ∧
        ∀ k (e : slot k=i),i≠i₀ →
          ServedAfterDeletion C {x | β k (e.symm ▸ x)=w k} := by
    by_cases hi : i=i₀
    · subst i
      exact ⟨C₀,fun _ => rfl,fun _ _ h => (h rfl).elim⟩
    · by_cases h : ∃ k,slot k=i
      · obtain ⟨k,e⟩ := h
        subst i
        obtain ⟨C,hC⟩ := hs k hi
        refine ⟨C,fun e => (hi e).elim,?_⟩
        intro j ej _
        have h := slot.injective ej
        subst j
        exact hC
      · obtain ⟨C⟩ := colorable_chi (deleteVertices (F i) (X i))
        exact ⟨C,fun e => (hi e).elim,fun k e _ => (h ⟨k,e⟩).elim⟩
  choose C hC using supply
  exact ⟨C,(hC i₀).1 rfl,fun k hn => (hC (slot k)).2 k rfl hn⟩

/-- In any actual active occurrence, every old color class meets the
neighborhood if the chosen bit parts block their local optima and the
target request (if any) is unserved. Global/local class equality is
exact, and a nondesignated non-target factor is seen completely. -/
theorem active_occurrence_blocked {I : Type*} {V : I→Type*} {A : Type*} {n : ℕ}
    [Fintype I] [∀ i,Fintype (V i)] (F : ∀ i,SimpleGraph (V i))
    (slot : Fin n↪I) (β : ∀ k,V (slot k)→Bool)
    (box : A→Cell n) (target : A→DirectTarget V)
    (hfree : DirectTargetFree slot box target)
    (C : (sigmaJoin F).Coloring (Fin (chi (sigmaJoin F))))
    (D : ∀ i,(F i).Coloring (Fin (chi (F i))))
    (hclass : ∀ i (x y : V i),D i x=D i y ↔ C ⟨i,x⟩=C ⟨i,y⟩)
    (w : Word n) (hw : ∀ k,Blocked (D (slot k)) (bitNeighborhood (β k)) (w k))
    (a : A) (ha : Matches (box a) w)
    (htarget : ∀ i (Q : Set (V i)),target a=some ⟨i,Q⟩ → ¬ Served (D i) Q) :
    Blocked C (directNeighbors slot β box target) a := by
  classical
  apply sigma_blocked_of_factor_classes _ _ C
  intro i x
  by_cases ht : ∃ Q : Set (V i),target a=some ⟨i,Q⟩
  · obtain ⟨Q,hQ⟩ := ht
    let N₀ : Unit→Set (V i) := fun _ => Qᶜ
    have hn : ¬ Served (D i) ((N₀ ())ᶜ) := by
      simpa [N₀] using htarget i Q hQ
    have hb := (blocked_iff_not_served (D i) N₀ ()).mpr hn
    obtain ⟨y,hy,hcol⟩ := hb (D i x)
    exact ⟨y,(direct_target_mem_iff slot β box target hfree a i Q hQ y).mpr hy,
      (hclass i y x).mp hcol⟩
  · have hn (q : Σ j,Set (V j)) (hq : target a=some q) : q.1≠i := by
      intro h
      rcases q with ⟨j,Q⟩
      change j=i at h
      subst j
      exact ht ⟨Q,hq⟩
    by_cases hslot : ∃ k,slot k=i
    · obtain ⟨k,hk⟩ := hslot
      subst i
      obtain ⟨y,hy,hcol⟩ := hw k (D (slot k) x)
      exact ⟨y,direct_active_bit_adjacent slot β box target a k w ha hn y hy,
        (hclass _ y x).mp hcol⟩
    · exact ⟨x,direct_nontarget_unused_mem slot β box target a i hn
        (fun k e => hslot ⟨k,e⟩) x,rfl⟩

/-- A local obstruction selection yields the literal extra-color
equality, by choosing exact global-local optimal palettes and blocked
parts on the actual designated slots. The selection hypothesis is only
about active occurrences and their unserved local request, not a
global blocking, coloring, loss, or criticality conclusion. -/
theorem direct_extra_from_local_selection {I : Type*} {V : I→Type*}
    {A : Type*} {n : ℕ} [Fintype I] [∀ i,Fintype (V i)] [Finite A]
    (F : ∀ i,SimpleGraph (V i)) (slot : Fin n↪I) (β : ∀ k,V (slot k)→Bool)
    (hbit : ∀ k,BitProperty (F (slot k)) (β k))
    (box : A→Cell n) (target : A→DirectTarget V) (hfree : DirectTargetFree slot box target)
    (hselect : ∀ (D : ∀ i,(F i).Coloring (Fin (chi (F i)))) (w : Word n),
      ∃ a : A,Matches (box a) w ∧
        ∀ i (Q : Set (V i)),target a=some ⟨i,Q⟩ → ¬ Served (D i) Q) :
    chi (extensionGraph (sigmaJoin F) (directNeighbors slot β box target)) =
      chi (sigmaJoin F)+1 := by
  classical
  apply extension_chi_eq_of_blocking
  intro C
  have h (i : I) := sigma_local_optimum C i
  choose D hD using h
  have hb (k : Fin n) := (hbit k).2.2.1 (D (slot k))
  choose w hw using hb
  obtain ⟨a,ha,ht⟩ := hselect D w
  exact ⟨a,active_occurrence_blocked F slot β box target hfree C D hD w hw a ha ht⟩

end DoubleCritical.V2
