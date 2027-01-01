module

public import DoubleCriticalV2.Selector.ParityReporting
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace DoubleCritical.V2.Parity

/-- Least positive multiple of four strictly greater than the number
of groups. -/
def cycleLength (b : ℕ) : ℕ := 4*(b/4+1)

theorem cycleLength_bounds (b : ℕ) :
    b < cycleLength b ∧ cycleLength b ≤ b+4 ∧ 4 ≤ cycleLength b ∧
      cycleLength b % 4 = 0 := by
  unfold cycleLength
  omega

theorem cycleLength_least (b ell : ℕ) (hb : b<ell) (hm : ell%4=0) :
    cycleLength b ≤ ell := by
  unfold cycleLength
  omega

def cycleSucc {ell : ℕ} (i : Fin ell) : Fin ell :=
  if h : i.val+1<ell then ⟨i.val+1,h⟩ else ⟨0,by have := i.isLt; omega⟩

def cyclePrev {ell : ℕ} (i : Fin ell) : Fin ell :=
  if i.val=0 then ⟨ell-1,by have := i.isLt; omega⟩ else
    ⟨i.val-1,by have := i.isLt; omega⟩

theorem cycle_succ_prev {ell : ℕ} (i : Fin ell) : cycleSucc (cyclePrev i)=i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h : i.val=0
  · have hz : ¬ ell-1+1<ell := by omega
    simp [cycleSucc,cyclePrev,h,hz]
  · have hz : i.val-1+1<ell := by omega
    simp [cycleSucc,cyclePrev,h,hz]; omega

theorem cycle_succ_ne_self {ell : ℕ} (hell : 2≤ell) (i : Fin ell) :
    cycleSucc i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  have hi := i.isLt
  by_cases hs : i.val+1<ell
  · simp [cycleSucc,hs] at he
  · simp [cycleSucc,hs] at he
    omega

theorem cycle_succ_ne_prev {ell : ℕ} (hell : 3≤ell) (i : Fin ell) :
    cycleSucc i ≠ cyclePrev i := by
  intro h
  have he := congrArg Fin.val h
  have hi := i.isLt
  have hS : (cycleSucc i).val = if i.val+1<ell then i.val+1 else 0 := by
    unfold cycleSucc
    split <;> rfl
  have hP : (cyclePrev i).val = if i.val=0 then ell-1 else i.val-1 := by
    unfold cyclePrev
    split <;> rfl
  rw [hS,hP] at he
  split at he <;> split at he <;> omega

/-- The cyclic colors are 0,0,1,1,..., including across the wrap. -/
def cycleColor {ell : ℕ} (i : Fin ell) : Bool :=
  decide (i.val % 4 ≥ 2)

theorem cycle_opposite_neighbors {ell : ℕ} (hmod : ell%4=0) (i : Fin ell) :
    cycleColor (cyclePrev i) = !cycleColor (cycleSucc i) := by
  have hi := i.isLt
  unfold cycleColor cyclePrev cycleSucc
  split <;> split
  all_goals
    simp only
    rw [← decide_not]
    congr 1
    apply propext
    omega

/-- A nonempty successor-closed set of cycle positions is the full
cycle. This proof follows the increasing indices to the wrap, then
from zero through every remaining position. -/
theorem cycle_closed_full {ell : ℕ}
    (S : Finset (Fin ell)) (hS : S.Nonempty)
    (hclosed : ∀ i ∈ S, cycleSucc i ∈ S) :
    S = Finset.univ := by
  classical
  obtain ⟨a,ha⟩ := hS
  have hpos : 0<ell := by have := a.isLt; omega
  have advance (i : Fin ell) (hi : i∈S) (k : ℕ) :
      ∀ hk : i.val+k<ell, (⟨i.val+k,hk⟩ : Fin ell) ∈ S := by
    induction k with
    | zero =>
      intro hk
      simpa using hi
    | succ k ih =>
      intro hk
      have hp : i.val+k<ell := by omega
      have hs := hclosed ⟨i.val+k,hp⟩ (ih hp)
      have he : cycleSucc (⟨i.val+k,hp⟩ : Fin ell) = ⟨i.val+(k+1),hk⟩ := by
        apply Fin.ext
        have hz : i.val+k+1<ell := by omega
        simp [cycleSucc,hz]; omega
      exact he ▸ hs
  have hlast : (⟨ell-1,by omega⟩ : Fin ell) ∈ S := by
    have ha' := a.isLt
    have hk : a.val+(ell-1-a.val)<ell := by omega
    have hs := advance a ha (ell-1-a.val) hk
    have he : (⟨a.val+(ell-1-a.val),hk⟩ : Fin ell) = ⟨ell-1,by omega⟩ :=
      Fin.ext (by change a.val+(ell-1-a.val)=ell-1; omega)
    exact he ▸ hs
  let z : Fin ell := ⟨0,hpos⟩
  have hz : z∈S := by
    have hs := hclosed ⟨ell-1,by omega⟩ hlast
    have he : cycleSucc (⟨ell-1,by omega⟩ : Fin ell) = z := by
      apply Fin.ext
      have hn : ¬ ell-1+1<ell := by omega
      simp [cycleSucc,hn,z]
    exact he ▸ hs
  apply Finset.eq_univ_of_forall
  intro i
  have hi : z.val+i.val<ell := by simp [z]
  have hs := advance z hz i.val hi
  have he : (⟨z.val+i.val,hi⟩ : Fin ell) = i := Fin.ext (by simp [z])
  exact he ▸ hs

variable {I L : Type*} [Fintype I] {ell : ℕ}

/-- For a fixed label, collect only the cycle positions reported by
actual groups. Duplicated reports cannot increase this cardinal. -/
noncomputable def reportedPositions (report : I → L × Fin ell) (a : L) : Finset (Fin ell) := by
  classical
  exact (Finset.univ.filter (fun g => (report g).1=a)).image (fun g => (report g).2)

theorem mem_reportedPositions (report : I → L × Fin ell) (a : L) (i : Fin ell) :
    i ∈ reportedPositions report a ↔ ∃ g, (report g).1=a ∧ (report g).2=i := by
  classical
  simp [reportedPositions,Finset.mem_image]

theorem reportedPositions_card_le (report : I → L × Fin ell) (a : L) :
    (reportedPositions report a).card ≤ Fintype.card I := by
  classical
  unfold reportedPositions
  calc
    _ ≤ (Finset.univ.filter (fun g => (report g).1=a)).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset I).card := Finset.card_filter_le _ _
    _ = Fintype.card I := Finset.card_univ

def Kept (report : I → L × Fin ell) (g : I) : Prop :=
  ¬ ∃ h : I, (report h).1=(report g).1 ∧ (report h).2=cycleSucc (report g).2

omit [Fintype I] in
theorem kept_of_no_successor (report : I → L × Fin ell) (g : I)
    (h : ∀ t, (report t).1=(report g).1 → (report t).2 ≠ cycleSucc (report g).2) :
    Kept report g := by
  rintro ⟨t,ht,he⟩
  exact h t ht he

/-- Every reported label has at least one kept report. Otherwise the
reported positions of that label would fill a cycle longer than I. -/
theorem kept_label_exists (report : I → L × Fin ell)
    (hbound : Fintype.card I<ell) (g : I) :
    ∃ t, (report t).1=(report g).1 ∧ Kept report t := by
  classical
  let a := (report g).1
  let S := reportedPositions report a
  have hS : S.Nonempty := ⟨(report g).2,(mem_reportedPositions report a _).mpr ⟨g,rfl,rfl⟩⟩
  by_contra hn
  have hc : ∀ i ∈ S, cycleSucc i∈S := by
    intro i hi
    obtain ⟨t,ht,he⟩ := (mem_reportedPositions report a i).mp hi
    have hnk : ¬ Kept report t := fun hh => hn ⟨t,ht,hh⟩
    obtain ⟨u,hu,hu'⟩ := Classical.not_not.mp hnk
    exact (mem_reportedPositions report a _).mpr ⟨u,hu.trans ht,hu'.trans (congrArg cycleSucc he)⟩
  have hfull := cycle_closed_full S hS hc
  have hcard := reportedPositions_card_le report a
  change S.card ≤ Fintype.card I at hcard
  rw [hfull,Finset.card_univ,Fintype.card_fin] at hcard
  omega

omit [Fintype I] in
/-- All other reports of the selected label use the predecessor of the
chosen report. They are suppressed by it, and cannot suppress it. -/
theorem kept_unique_of_predecessors (report : I → L × Fin ell)
    (hell : 3≤ell) (g : I)
    (hother : ∀ t, t≠g → (report t).1=(report g).1 →
      (report t).2=cyclePrev (report g).2) :
    Kept report g ∧
      ∀ t, (report t).1=(report g).1 → Kept report t → t=g := by
  classical
  constructor
  · rintro ⟨t,ht,he⟩
    by_cases hh : t=g
    · subst t
      exact cycle_succ_ne_self (by omega) _ he.symm
    · have hprev := hother t hh ht
      exact cycle_succ_ne_prev hell _ (he.symm.trans hprev)
  · intro t ht hk
    by_contra hh
    have hp := hother t hh ht
    apply hk
    exact ⟨g,ht.symm,((congrArg cycleSucc hp).trans (cycle_succ_prev _)).symm⟩

end DoubleCritical.V2.Parity
