module

public import DoubleCriticalV2.Cube.PhysicalWordLift
public import Mathlib.Basic.Finite.Sigma

@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.Cube
open DoubleCritical.ProductIsolation

universe u v z

/-- One actual finite local selector and its coordinate embedding into
a reserved cell; blockedDirs directions remain free in every lifted box. -/
structure PlacedSelector {n : ℕ} {J : Type u} {L : Type v}
    (B : J→Finset L) (parent : Cell n) (blockedDirs : Directions n) where
  width : ℕ
  A : Type u
  cells : A→Cell width
  label : A→L
  finiteA : Finite A
  embedding : Fin width ↪ Fin n
  free : ∀ i,parent (embedding i)=none
  avoids : ∀ j∈blockedDirs, ¬∃ i,embedding i=j
  selector : OccurrenceSelector B cells label

theorem placed_selector_exists {n r : ℕ} {T : Type z} {F : T→Directions n}
    (S : IndexedCells T n F) (t : T) (blockedDirs : Directions n)
    (hsub : blockedDirs ⊆ F t) (hprot : blockedDirs.card≤1) (hF : (F t).card=r)
    {J : Type u} [Fintype J] {L : Type v} (B : J→Finset L) (b s0 j : ℕ)
    (hJ : Fintype.card J≤b) (hB : ∀ g,(B g).Nonempty)
    (hsize : ∀ g,(B g).card≤s0) (hcap : s0*(b+4)≤2^j)
    (hr : r=1+b*(6*j+2)) :
    Nonempty (PlacedSelector B (S.reservedCell t) blockedDirs) := by
  classical
  obtain ⟨m,A,cells,label,hm,hfinite,hsel⟩ :=
    Parity.occurrence_selector_exists B b s0 j hJ hB hsize hcap
  have hroom : m≤(F t).card-blockedDirs.card := by
    rw [hF,hr]
    omega
  obtain ⟨e,hfree,hoff,_⟩ := S.local_placement t blockedDirs hsub hroom
  exact ⟨⟨m,A,cells,label,hfinite,e,hfree,hoff,hsel⟩⟩

/-- The full layout records a unique cube partition and one placed
selector for each target. Variable alphabets and block types are retained. -/
structure TargetLayout {n : ℕ} {T : Type z} {J : T→Type u} {L : T→Type v}
    (B : ∀ t,J t→Finset (L t)) (targetBit : T→Option (Fin n)) where
  directions : T→Directions n
  protected_mem : ∀ t, protectedDirections (targetBit t) ⊆ directions t
  schedule : IndexedCells T n directions
  placed : ∀ t, PlacedSelector (B t) (schedule.reservedCell t)
    (protectedDirections (targetBit t))

/-- Exact reserved-cell existence from the two manuscript inequalities
and the local alphabet capacity; no local selector existence is assumed. -/
theorem target_layout_exists {n : ℕ} {T : Type z} [Fintype T]
    {J : T→Type u} [∀ t,Fintype (J t)] {L : T→Type v}
    (B : ∀ t,J t→Finset (L t)) (targetBit : T→Option (Fin n)) (b s0 j : ℕ)
    (hJ : ∀ t,Fintype.card (J t)≤b)
    (hB : ∀ t g,(B t g).Nonempty) (hsize : ∀ t g,(B t g).card≤s0)
    (hcap : s0*(b+4)≤2^j)
    (hn : 2*(1+b*(6*j+2))≤n)
    (hcount : Fintype.card T<2^(n-2*(1+b*(6*j+2)))) :
    Nonempty (TargetLayout B targetBit) := by
  classical
  let r := 1+b*(6*j+2)
  obtain ⟨F,hprot,hF,⟨S⟩⟩ := indexed_target_cells_exists targetBit
    (r:=r) (by unfold r; omega) hn hcount
  have h (t : T) : Nonempty (PlacedSelector (B t) (S.reservedCell t)
      (protectedDirections (targetBit t))) :=
    placed_selector_exists S t (protectedDirections (targetBit t)) (hprot t)
      (protectedDirections_card_le (targetBit t)) (hF t) (B t) b s0 j
      (hJ t) (hB t) (hsize t) hcap rfl
  exact ⟨⟨F,hprot,S,fun t => Classical.choice (h t)⟩⟩

namespace TargetLayout

variable {n : ℕ} {T : Type z} {J : T→Type u} {L : T→Type v}
variable {B : ∀ t,J t→Finset (L t)} {targetBit : T→Option (Fin n)}
variable (D : TargetLayout B targetBit)

/-- One vertex per actual box occurrence, plus one per leftover word. -/
abbrev Occurrence := (Σ t : T,(D.placed t).A) ⊕ {x : Word n // D.schedule.outside x}

theorem occurrence_finite [Fintype T] : Finite D.Occurrence := by
  classical
  have (t : T) : Fintype (D.placed t).A := @Fintype.ofFinite _ (D.placed t).finiteA
  have : Fintype (Word n) := by unfold Word; infer_instance
  have : Fintype {x : Word n // D.schedule.outside x} := Fintype.ofFinite _
  unfold Occurrence
  infer_instance

def parentOf : D.Occurrence → D.schedule.CellIndex
  | Sum.inl a => Sum.inl a.1
  | Sum.inr x => Sum.inr x

noncomputable def box : D.Occurrence → Cell n
  | Sum.inl a => liftCell (D.schedule.reservedCell a.1) (D.placed a.1).embedding
      ((D.placed a.1).cells a.2)
  | Sum.inr x => point x.val

theorem matches_parent (a : D.Occurrence) (x : Word n) (ha : Matches (D.box a) x) :
    Matches (D.schedule.partitionCell (D.parentOf a)) x := by
  rcases a with a|y
  · exact ((matches_liftCell_iff (D.schedule.reservedCell a.1) (D.placed a.1).embedding
      ((D.placed a.1).cells a.2) x (D.placed a.1).free).mp ha).1
  · exact ha

theorem box_parent_fixed (a : D.Occurrence) (i : Fin n) (b : Bool)
    (hb : D.schedule.partitionCell (D.parentOf a) i=some b) :
    D.box a i=some b := by
  rcases a with a|y
  · exact liftCell_parent_fixed (D.schedule.reservedCell a.1) (D.placed a.1).embedding
      ((D.placed a.1).cells a.2) (D.placed a.1).free i b hb
  · exact hb

theorem different_parents_disjoint (a b : D.Occurrence)
    (h : D.parentOf a≠D.parentOf b) :
    Disjoint (D.box a) (D.box b) := by
  rintro ⟨x,ha,hb⟩
  exact D.schedule.partition_disjoint _ _ h ⟨x,D.matches_parent a x ha,D.matches_parent b x hb⟩

theorem active_parent_unique (c : D.schedule.CellIndex) (x : Word n)
    (hc : Matches (D.schedule.partitionCell c) x) (a : D.Occurrence)
    (ha : Matches (D.box a) x) : D.parentOf a=c := by
  classical
  by_contra h
  exact D.schedule.partition_disjoint _ _ h ⟨x,D.matches_parent a x ha,hc⟩

theorem designated_free (t : T) (a : (D.placed t).A) (i : Fin n)
    (hi : targetBit t=some i) : D.box (Sum.inl ⟨t,a⟩) i=none := by
  have hp : i∈protectedDirections (targetBit t) := by rw [hi]; simp [protectedDirections]
  exact liftCell_unused_free (D.schedule.reservedCell t) (D.placed t).embedding
    ((D.placed t).cells a) i
    ((D.schedule.reserved_free_iff t i).mpr (D.protected_mem t hp)) ((D.placed t).avoids i hp)

/-- A prescribed value in the protected target bit is always allowed,
independently of which local box occurrence is selected. -/
theorem designated_bit_permitted (t : T) (a : (D.placed t).A)
    (i : Fin n) (v : Bool) (hi : targetBit t=some i) :
    AllowsPrescription (D.box (Sum.inl ⟨t,a⟩)) (some (i,v)) := by
  intro b hb
  rw [D.designated_free t a i hi] at hb
  cases hb

/-- The active labels in an actual reserved target cell have exactly
their original target-dependent label type. -/
noncomputable def targetActiveLabels (t : T) (x : Word n) : Set (L t) :=
  activeLabels (fun a => D.box (Sum.inl ⟨t,a⟩)) (D.placed t).label x

theorem target_active_transversal (t : T) (x : Word n)
    (hx : Matches (D.schedule.reservedCell t) x) :
    Transversal (B t) (D.targetActiveLabels t x) :=
  lifted_active_transversal (B t) (D.schedule.reservedCell t) (D.placed t).embedding
    (D.placed t).cells (D.placed t).label (D.placed t).free (D.placed t).selector x hx

theorem target_word (t : T) (U : Set (L t)) (hU : Transversal (B t) U) :
    ∃ x : Word n, Matches (D.schedule.reservedCell t) x ∧
      D.targetActiveLabels t x ⊆ U ∧
      ∀ a : D.Occurrence, Matches (D.box a) x → D.parentOf a=Sum.inl t := by
  obtain ⟨x,hx,hu⟩ := lifted_target_word (B t) (D.schedule.reservedCell t) (D.placed t).embedding
    (D.placed t).cells (D.placed t).label (D.placed t).free (D.placed t).selector U hU
  exact ⟨x,hx,hu,fun a ha => D.active_parent_unique (Sum.inl t) x hx a ha⟩

theorem isolated_word (t : T) (a : (D.placed t).A) (U : Set (L t))
    (p : Option (Fin n × Bool)) (hU : Transversal (B t) U) (ha : (D.placed t).label a∈U)
    (hp : AllowsPrescription (D.box (Sum.inl ⟨t,a⟩)) p) :
    ∃ x : Word n, Matches (D.schedule.reservedCell t) x ∧
      Matches (D.box (Sum.inl ⟨t,a⟩)) x ∧ MeetsPrescription x p ∧
      D.targetActiveLabels t x ⊆ U ∧
      (∀ a' : (D.placed t).A, Matches (D.box (Sum.inl ⟨t,a'⟩)) x →
        (D.placed t).label a'=(D.placed t).label a → a'=a) ∧
      (∀ z : D.Occurrence, Matches (D.box z) x → D.parentOf z=Sum.inl t) := by
  obtain ⟨x,hx,hm,hp',hu,hpriv⟩ :=
    lifted_isolated_word (B t) (D.schedule.reservedCell t) (D.placed t).embedding
      (D.placed t).cells (D.placed t).label (D.placed t).free (D.placed t).selector
      U a p hU ha hp
  exact ⟨x,hx,hm,hp',hu,hpriv,fun z hz => D.active_parent_unique (Sum.inl t) x hx z hz⟩

theorem leftover_word (x : {w : Word n // D.schedule.outside w})
    (p : Option (Fin n × Bool))
    (hp : AllowsPrescription (D.box (Sum.inr x)) p) :
    Matches (D.box (Sum.inr x)) x.val ∧ MeetsPrescription x.val p ∧
      ∀ a : D.Occurrence, Matches (D.box a) x.val → a=Sum.inr x := by
  have hm : Matches (D.box (Sum.inr x)) x.val := (matches_point_iff x.val x.val).mpr rfl
  have hp' : MeetsPrescription x.val p := by
    cases p with
    | none => trivial
    | some p =>
      change x.val p.1=p.2
      exact (hp (x.val p.1) rfl).symm
  refine ⟨hm,hp',?_⟩
  intro a ha
  have h := D.active_parent_unique (Sum.inr x) x.val hm a ha
  cases a with
  | inl a => cases h
  | inr y =>
    have he : y=x := Sum.inr.inj h
    exact congrArg Sum.inr he

/-- Nonempty block lists ensure every word has at least one active box.
The leftover case has exactly its own point occurrence. -/
theorem active_occurrence_exists (hJ : ∀ t, Nonempty (J t)) (x : Word n) :
    ∃ a : D.Occurrence, Matches (D.box a) x := by
  obtain ⟨c,hc⟩ := D.schedule.partition_cover x
  rcases c with t|y
  · obtain ⟨g⟩ := hJ t
    obtain ⟨l,_,hl⟩ := D.target_active_transversal t x hc g
    obtain ⟨a,_,ha⟩ := hl
    exact ⟨Sum.inl ⟨t,a⟩,ha⟩
  · exact ⟨Sum.inr y,hc⟩

theorem inactive_disagreement (a : D.Occurrence) (x : Word n)
    (ha : ¬ Matches (D.box a) x) :
    ∃ i b,D.box a i=some b ∧ x i≠b := by
  classical
  by_contra hn
  apply ha
  intro i b hb
  by_contra h
  exact hn ⟨i,b,hb,h⟩

/-- When the chosen word is in a target cell, every inactive occurrence
has a fixed disagreement away from that target's designated coordinate.
For other parents, the disagreement is fixed already by both parents;
within the chosen parent it is fixed by the occurrence itself. -/
theorem inactive_target_disagreement (t : T) (x : Word n)
    (hx : Matches (D.schedule.reservedCell t) x)
    (a : D.Occurrence) (ha : ¬ Matches (D.box a) x) :
    ∃ j b, D.box a j=some b ∧ x j≠b ∧
      ∀ i, targetBit t=some i → j≠i := by
  classical
  by_cases hpar : D.parentOf a=Sum.inl t
  · have hbad : ∃ j b,D.box a j=some b ∧ x j≠b := by
      by_contra hn
      apply ha
      intro j b hb
      by_contra hne
      exact hn ⟨j,b,hb,hne⟩
    obtain ⟨j,b,hb,hne⟩ := hbad
    refine ⟨j,b,hb,hne,?_⟩
    intro i hi he
    subst i
    rcases a with a|y
    · have ht : a.1=t := Sum.inl.inj hpar
      rcases a with ⟨s,u⟩
      change s=t at ht
      subst s
      rw [D.designated_free t u j hi] at hb
      cases hb
    · cases hpar
  · have hc : Disjoint (D.schedule.partitionCell (Sum.inl t))
        (D.schedule.partitionCell (D.parentOf a)) :=
      D.schedule.partition_disjoint _ _ (fun he => hpar he.symm)
    obtain ⟨j,b,c,hb,hc',hne⟩ := (disjoint_iff_conflict _ _).mp hc
    have hfixed := D.box_parent_fixed a j c hc'
    have hword := hx j b hb
    refine ⟨j,c,hfixed,fun h => hne (hword.symm.trans h),?_⟩
    intro i hi he
    subst i
    have hp : j∈protectedDirections (targetBit t) := by rw [hi]; simp [protectedDirections]
    have hfree := (D.schedule.reserved_free_iff t j).mpr (D.protected_mem t hp)
    change D.schedule.reservedCell t j=some b at hb
    rw [hfree] at hb
    cases hb

end TargetLayout
end DoubleCritical.V2
