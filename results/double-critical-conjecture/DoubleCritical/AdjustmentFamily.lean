module

public import DoubleCritical.AdjustmentStability

/-! # Simultaneous marked-level adjustment with distinct vertices (§5.1).
Finite induction accumulates at most h changes per phase. The sufficient
inequality (f+1)h≤p ensures fresh one-level adjustments. -/

@[expose] public section

namespace DoubleCritical.MarkedAdjustment

universe u v
variable {V : Type u} {P : Type v} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (old trace : P → Finset V) (M : Finset V) (p h : ℕ)

structure PartialFamily (S : Finset P) (U : Finset V) where
  level : P → Finset V
  changed : P → Finset V
  size : ∀ i∈S,(level i).card=p
  markedTrace : ∀ i∈S, level i∩M=trace i
  changedBound : ∀ i∈S,(changed i).card≤h
  changedUnmarked : ∀ i∈S, Disjoint (changed i) M
  fresh : ∀ i∈S, Disjoint (changed i) U
  untouched : ∀ i∈S,∀ x, x∉M → x∉changed i → (x∈level i↔x∈old i)
  pairwiseFresh : ∀ i∈S,∀ j∈S, i≠j → Disjoint (changed i) (changed j)

omit [Fintype P] in
theorem partialFamily_exists (hOld : ∀ i,(old i).card=p) (hTrace : ∀ i,trace i⊆M)
    (hM : M.card≤h) (hroom : 2*p≤Fintype.card V)
    (S : Finset P) (U : Finset V) (hbudget : U.card+(S.card+1)*h≤p) :
    Nonempty (PartialFamily old trace M p h S U) := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    refine ⟨{
      level := fun _=>∅
      changed := fun _=>∅
      size := ?_
      markedTrace := ?_
      changedBound := ?_
      changedUnmarked := ?_
      fresh := ?_
      untouched := ?_
      pairwiseFresh := ?_ }⟩ <;> simp
  | @insert i S hi ih =>
    have hb0 : U.card+S.card*h+h+h≤p := by
      rw [Finset.card_insert_of_notMem hi] at hbudget
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using hbudget
    have hb : U.card+2*h≤p := by omega
    obtain ⟨a⟩ := restore_one (old i) M (trace i) U p h (hOld i) (hTrace i) hM hb hroom
    have hu : (U∪a.changed).card≤U.card+h :=
      (Finset.card_union_le U a.changed).trans (by have hh:=a.changedBound; omega)
    have hnext : (U∪a.changed).card+(S.card+1)*h≤p := by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    obtain ⟨b⟩ := ih (U∪a.changed) hnext
    let level : P→Finset V := fun j => if j=i then a.level else b.level j
    let changed : P→Finset V := fun j => if j=i then a.changed else b.changed j
    refine ⟨{
      level := level
      changed := changed
      size := ?_
      markedTrace := ?_
      changedBound := ?_
      changedUnmarked := ?_
      fresh := ?_
      untouched := ?_
      pairwiseFresh := ?_ }⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simp [level,a.size]
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simpa [level,hn] using b.size j hj
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simp [level,a.trace]
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simpa [level,hn] using b.markedTrace j hj
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simp [changed,a.changedBound]
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simpa [changed,hn] using b.changedBound j hj
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simpa [changed] using a.changedUnmarked
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simpa [changed,hn] using b.changedUnmarked j hj
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simpa [changed] using a.fresh
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simp only [changed,ite_eq_right hn]
        exact (b.fresh j hj).mono_right Finset.subset_union_left
    · intro j hj x hx hc
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; simpa [level,changed] using a.untouched x hx (by simpa [changed] using hc)
      · have hn : j≠i := fun he => hi (he ▸ hj)
        simpa [level,changed,hn] using b.untouched j hj x hx (by simpa [changed,hn] using hc)
    · intro j hj l hl hne
      rcases Finset.mem_insert.mp hj with he | hj <;> rcases Finset.mem_insert.mp hl with hf | hl
      · subst j; subst l; exact (hne rfl).elim
      · subst j
        simp only [changed,ite_eq_left rfl,ite_eq_right hne.symm]
        exact ((b.fresh l hl).mono_right Finset.subset_union_right).symm
      · subst l
        simp only [changed,ite_eq_right hne,ite_eq_left rfl]
        exact (b.fresh j hj).mono_right Finset.subset_union_right
      · have hji : j≠i := fun he => hi (he ▸ hj)
        have hli : l≠i := fun he => hi (he ▸ hl)
        simpa [changed,hji,hli] using b.pairwiseFresh j hj l hl hne

theorem adjusted_family_exists (hOld : ∀ i,(old i).card=p) (hTrace : ∀ i,trace i⊆M)
    (hM : M.card≤h) (hroom : 2*p≤Fintype.card V)
    (hbudget : (Fintype.card P+1)*h≤p) :
    Nonempty (FamilyData (P:=P) M p h) := by
  obtain ⟨a⟩ := partialFamily_exists old trace M p h hOld hTrace hM hroom Finset.univ ∅ (by simpa using hbudget)
  exact ⟨{
    original := old
    trace := trace
    adjusted := a.level
    changed := a.changed
    size := fun i=>a.size i (Finset.mem_univ _)
    markedTrace := fun i=>a.markedTrace i (Finset.mem_univ _)
    changedBound := fun i=>a.changedBound i (Finset.mem_univ _)
    untouched := fun i x hx hc=>a.untouched i (Finset.mem_univ _) x hx hc
    pairwiseFresh := fun i j hne=>a.pairwiseFresh i (Finset.mem_univ _) j (Finset.mem_univ _) hne }⟩

end DoubleCritical.MarkedAdjustment
