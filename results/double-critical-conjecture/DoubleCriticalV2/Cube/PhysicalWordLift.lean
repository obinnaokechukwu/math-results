module

public import DoubleCriticalV2.Selector.ParityOccurrenceSelector
public import DoubleCriticalV2.Cube.IndexedCellPlacement

@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.Cube
open DoubleCritical.ProductIsolation

/-- Insert a word in the selected coordinates and leave every other
coordinate equal to the ambient base word. -/
noncomputable def liftWord {m n : ℕ} (e : Fin m ↪ Fin n)
    (localWord : Word m) (base : Word n) : Word n := by
  classical
  exact fun j => if h : ∃ i, e i=j then localWord (Classical.choose h) else base j

theorem liftWord_on {m n : ℕ} (e : Fin m ↪ Fin n)
    (localWord : Word m) (base : Word n) (i : Fin m) :
    liftWord e localWord base (e i)=localWord i := by
  classical
  have h : ∃ k, e k=e i := ⟨i,rfl⟩
  unfold liftWord
  rw [dite_eq_left h]
  exact congrArg localWord (e.injective (Classical.choose_spec h))

theorem liftWord_off {m n : ℕ} (e : Fin m ↪ Fin n)
    (localWord : Word m) (base : Word n) (j : Fin n) (h : ¬∃ i,e i=j) :
    liftWord e localWord base j=base j := by
  classical
  unfold liftWord
  exact dite_eq_right h

theorem liftWord_parent {m n : ℕ} (parent : Cell n) (e : Fin m ↪ Fin n)
    (localWord : Word m) (base : Word n) (hbase : Matches parent base)
    (hfree : ∀ i,parent (e i)=none) : Matches parent (liftWord e localWord base) := by
  intro j b hb
  have h : ¬∃ i,e i=j := by
    rintro ⟨i,rfl⟩
    rw [hfree i] at hb
    cases hb
  exact (liftWord_off e localWord base j h).trans (hbase j b hb)

theorem liftWord_local {m n : ℕ} (e : Fin m ↪ Fin n)
    (localWord : Word m) (base : Word n) :
    (fun i => liftWord e localWord base (e i))=localWord := by
  funext i
  exact liftWord_on e localWord base i

theorem liftWord_matches {m n : ℕ} (parent : Cell n) (e : Fin m ↪ Fin n)
    (box : Cell m) (localWord : Word m) (base : Word n)
    (hbase : Matches parent base) (hfree : ∀ i,parent (e i)=none) :
    Matches (liftCell parent e box) (liftWord e localWord base) ↔ Matches box localWord := by
  rw [matches_liftCell_iff parent e box _ hfree,liftWord_local]
  exact ⟨And.right,fun h => ⟨liftWord_parent parent e localWord base hbase hfree,h⟩⟩

theorem exists_word_prescription {n : ℕ} (parent : Cell n)
    (p : Option (Fin n × Bool)) (hp : AllowsPrescription parent p) :
    ∃ x : Word n, Matches parent x ∧ MeetsPrescription x p := by
  classical
  cases p with
  | none =>
    obtain ⟨x,hx⟩ := matches_exists parent
    exact ⟨x,hx,trivial⟩
  | some p =>
    let x : Word n := fun i => if i=p.1 then p.2 else (parent i).getD false
    refine ⟨x,?_,?_⟩
    · intro i b hb
      by_cases hi : i=p.1
      · subst i
        simpa [x] using hp b hb
      · simp [x,hi,hb]
    · change x p.1=p.2
      simp [x]

/-- Any physical word in a parent sees exactly the local active family.
This is true even for an empty local coordinate set. -/
theorem activeLabels_lift {m n : ℕ} {A L : Type*} (parent : Cell n)
    (e : Fin m ↪ Fin n) (cells : A→Cell m) (label : A→L)
    (hfree : ∀ i,parent (e i)=none) (x : Word n) (hx : Matches parent x) :
    activeLabels (fun a => liftCell parent e (cells a)) label x =
      activeLabels cells label (fun i => x (e i)) := by
  ext l
  constructor
  · rintro ⟨a,ha,hm⟩
    exact ⟨a,ha,((matches_liftCell_iff parent e (cells a) x hfree).mp hm).2⟩
  · rintro ⟨a,ha,hm⟩
    exact ⟨a,ha,(matches_liftCell_iff parent e (cells a) x hfree).mpr ⟨hx,hm⟩⟩

theorem lifted_active_transversal {m n : ℕ} {J A L : Type*} (B : J→Finset L)
    (parent : Cell n) (e : Fin m ↪ Fin n) (cells : A→Cell m) (label : A→L)
    (hfree : ∀ i,parent (e i)=none) (hS : OccurrenceSelector B cells label)
    (x : Word n) (hx : Matches parent x) :
    Transversal B (activeLabels (fun a => liftCell parent e (cells a)) label x) := by
  rw [activeLabels_lift parent e cells label hfree x hx]
  exact hS.active_transversal _

theorem lifted_target_word {m n : ℕ} {J A L : Type*} (B : J→Finset L)
    (parent : Cell n) (e : Fin m ↪ Fin n) (cells : A→Cell m) (label : A→L)
    (hfree : ∀ i,parent (e i)=none) (hS : OccurrenceSelector B cells label)
    (D : Set L) (hD : Transversal B D) :
    ∃ x : Word n, Matches parent x ∧
      activeLabels (fun a => liftCell parent e (cells a)) label x ⊆ D := by
  obtain ⟨y,hy⟩ := hS.target_word D hD
  obtain ⟨base,hbase⟩ := matches_exists parent
  let x := liftWord e y base
  have hx := liftWord_parent parent e y base hbase hfree
  refine ⟨x,hx,?_⟩
  rw [activeLabels_lift parent e cells label hfree x hx,liftWord_local]
  exact hy

/-- Lift a private local occurrence with one optional physical bit.
Inside the image the selector honors that bit; outside the image its
value belongs to the parent word and cannot change the local word. -/
theorem lifted_isolated_word {m n : ℕ} {J A L : Type*} (B : J→Finset L)
    (parent : Cell n) (e : Fin m ↪ Fin n) (cells : A→Cell m) (label : A→L)
    (hfree : ∀ i,parent (e i)=none) (hS : OccurrenceSelector B cells label)
    (D : Set L) (a : A) (p : Option (Fin n × Bool))
    (hD : Transversal B D) (ha : label a∈D)
    (hp : AllowsPrescription (liftCell parent e (cells a)) p) :
    ∃ x : Word n, Matches parent x ∧ Matches (liftCell parent e (cells a)) x ∧
      MeetsPrescription x p ∧
      activeLabels (fun a => liftCell parent e (cells a)) label x ⊆ D ∧
      ∀ a', Matches (liftCell parent e (cells a')) x → label a'=label a → a'=a := by
  classical
  have glue (y : Word m) (base : Word n) (hbase : Matches parent base)
      (hy : Matches (cells a) y) (hd : activeLabels cells label y ⊆ D)
      (hu : ∀ a', Matches (cells a') y → label a'=label a → a'=a) :
      let x := liftWord e y base
      Matches parent x ∧ Matches (liftCell parent e (cells a)) x ∧
        activeLabels (fun a => liftCell parent e (cells a)) label x ⊆ D ∧
        ∀ a', Matches (liftCell parent e (cells a')) x → label a'=label a → a'=a := by
    let x := liftWord e y base
    have hx := liftWord_parent parent e y base hbase hfree
    refine ⟨hx,(liftWord_matches parent e (cells a) y base hbase hfree).mpr hy,?_,?_⟩
    · rw [activeLabels_lift parent e cells label hfree x hx,liftWord_local]
      exact hd
    · intro a' hm he
      exact hu a' ((liftWord_matches parent e (cells a') y base hbase hfree).mp hm) he
  cases p with
  | none =>
    obtain ⟨y,hy,_,hd,hu⟩ := hS.isolated_word D a none hD ha trivial
    obtain ⟨base,hbase⟩ := matches_exists parent
    obtain ⟨hx,hm,hlabels,hpriv⟩ := glue y base hbase hy hd hu
    exact ⟨liftWord e y base,hx,hm,trivial,hlabels,hpriv⟩
  | some p =>
    by_cases h : ∃ i,e i=p.1
    · obtain ⟨i,hi⟩ := h
      have hallow : AllowsPrescription (cells a) (some (i,p.2)) := by
        intro b hb
        exact hp b (hi ▸ ((liftCell_on parent e (cells a) i).trans hb))
      obtain ⟨y,hy,hbit,hd,hu⟩ := hS.isolated_word D a (some (i,p.2)) hD ha hallow
      obtain ⟨base,hbase⟩ := matches_exists parent
      obtain ⟨hx,hm,hlabels,hpriv⟩ := glue y base hbase hy hd hu
      have hv : MeetsPrescription (liftWord e y base) (some p) := by
        change liftWord e y base p.1=p.2
        rw [← hi,liftWord_on]
        exact hbit
      exact ⟨liftWord e y base,hx,hm,hv,hlabels,hpriv⟩
    · have hallow : AllowsPrescription parent (some p) := by
        intro b hb
        exact hp b ((liftCell_off parent e (cells a) p.1 h).trans hb)
      obtain ⟨base,hbase,hbit⟩ := exists_word_prescription parent (some p) hallow
      obtain ⟨y,hy,_,hd,hu⟩ := hS.isolated_word D a none hD ha trivial
      obtain ⟨hx,hm,hlabels,hpriv⟩ := glue y base hbase hy hd hu
      have hv : MeetsPrescription (liftWord e y base) (some p) := by
        change liftWord e y base p.1=p.2
        rw [liftWord_off e y base p.1 h]
        exact hbit
      exact ⟨liftWord e y base,hx,hm,hv,hlabels,hpriv⟩

end DoubleCritical.V2
