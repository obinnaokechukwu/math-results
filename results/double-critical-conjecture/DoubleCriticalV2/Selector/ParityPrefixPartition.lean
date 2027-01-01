module

public import DoubleCriticalV2.Selector.ParityTwinLift
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace DoubleCritical.V2.Parity

open DoubleCritical.Cube

/-- A prefix partition has one subcube for each label; its fixed
coordinates are exactly an initial segment. -/
structure PrefixPartition (j : ℕ) (L : Type*) where
  code : L → Cell j
  report : Word j → L
  report_iff : ∀ a x, report x=a ↔ Matches (code a) x
  prefix_length : ∀ a, ∃ d ≤ j, ∀ i : Fin j, code a i ≠ none ↔ i.val<d

theorem matches_cons_cell {j : ℕ} (b : Bool) (C : Cell j) (x : Word (j+1)) :
    Matches (Fin.cons (α := fun _ : Fin (j+1) => Option Bool) (some b) C) x ↔ x 0=b ∧ Matches C (fun i => x i.succ) := by
  constructor
  · intro h
    exact ⟨h 0 b (Fin.cons_zero _ _),
      fun i c hc => h i.succ c ((Fin.cons_succ _ _ _).trans hc)⟩
  · rintro ⟨h0,hrest⟩ i c hc
    refine Fin.cases (motive := fun t => (Fin.cons (α := fun _ : Fin (j+1) => Option Bool) (some b) C) t = some c → x t=c)
      ?_ (fun k => ?_) i hc
    · intro he
      exact h0.trans (Option.some.inj (by simpa only [Fin.cons_zero] using he))
    · intro he
      exact hrest k c (by simpa only [Fin.cons_succ] using he)

theorem prefix_cons {j : ℕ} (b : Bool) (C : Cell j) (d : ℕ)
    (hd : d≤j) (h : ∀ i : Fin j, C i ≠ none ↔ i.val<d) :
    ∃ e ≤ j+1, ∀ i : Fin (j+1), (Fin.cons (α := fun _ : Fin (j+1) => Option Bool) (some b) C) i ≠ none ↔ i.val<e := by
  refine ⟨d+1,by omega,?_⟩
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rw [Fin.cons_succ,h k]
    change k.val<d ↔ k.val+1<d+1
    omega

def singletonPrefix (j : ℕ) : PrefixPartition j (Fin 1) where
  code := fun _ _ => none
  report := fun _ => 0
  report_iff := by
    intro a x
    constructor
    · intro _ i b h
      cases h
    · intro _
      exact Subsingleton.elim _ _
  prefix_length := by
    intro a
    exact ⟨0,Nat.zero_le _,by simp⟩

/-- Split the root prefix into its two children, then use the
two recursively constructed prefix partitions. -/
def splitPrefix {j : ℕ} {L R : Type*}
    (P : PrefixPartition j L) (Q : PrefixPartition j R) :
    PrefixPartition (j+1) (L ⊕ R) where
  code := Sum.elim (fun a => Fin.cons (some false) (P.code a))
    (fun b => Fin.cons (some true) (Q.code b))
  report := fun x => if x 0 then Sum.inr (Q.report (fun i => x i.succ))
    else Sum.inl (P.report (fun i => x i.succ))
  report_iff := by
    intro a x
    rcases a with a|a
    · change (if x 0 then Sum.inr (Q.report (fun i => x i.succ))
        else Sum.inl (P.report (fun i => x i.succ))) = Sum.inl a ↔
        Matches (Fin.cons (some false) (P.code a)) x
      rw [matches_cons_cell]
      cases x 0 <;> simp [P.report_iff]
    · change (if x 0 then Sum.inr (Q.report (fun i => x i.succ))
        else Sum.inl (P.report (fun i => x i.succ))) = Sum.inr a ↔
        Matches (Fin.cons (some true) (Q.code a)) x
      rw [matches_cons_cell]
      cases x 0 <;> simp [Q.report_iff]
  prefix_length := by
    intro a
    rcases a with a|a
    · obtain ⟨d,hd,h⟩ := P.prefix_length a
      exact prefix_cons false (P.code a) d hd h
    · obtain ⟨d,hd,h⟩ := Q.prefix_length a
      exact prefix_cons true (Q.code a) d hd h

def relabelPrefix {j : ℕ} {L R : Type*} (e : L ≃ R)
    (P : PrefixPartition j L) : PrefixPartition j R where
  code := fun a => P.code (e.symm a)
  report := fun x => e (P.report x)
  report_iff := by
    intro a x
    exact (show e (P.report x)=a ↔ P.report x=e.symm a from
      ⟨fun h => e.injective (h.trans (e.apply_symm_apply a).symm),
        fun h => (congrArg e h).trans (e.apply_symm_apply a)⟩).trans
      (P.report_iff (e.symm a) x)
  prefix_length := fun a => P.prefix_length (e.symm a)

/-- Prefix partitions exist for every positive label count at most 2^j.
This uses recursive binary splitting rather than shortest-prefix order;
the output is exactly a partition into prefixes with one code per label. -/
theorem prefix_partition_exists (j k : ℕ) (hk : 0<k) (hcap : k≤2^j) :
    Nonempty (PrefixPartition j (Fin k)) := by
  induction j generalizing k with
  | zero =>
    have he : k=1 := by simp at hcap; omega
    subst k
    exact ⟨singletonPrefix 0⟩
  | succ j ih =>
    by_cases h : k=1
    · subst k
      exact ⟨singletonPrefix (j+1)⟩
    · let a := min (2^j) (k-1)
      let b := k-a
      have hpow : 0<(2:ℕ)^j := Nat.pow_pos (by decide)
      have hcap' : k≤2^j+2^j := by
        simpa only [pow_succ,Nat.mul_two] using hcap
      have ha : 0<a := by
        dsimp [a]
        omega
      have hab : a+b=k := by
        dsimp [a,b]
        omega
      have hb : 0<b := by
        dsimp [a,b]
        omega
      have hac : a≤2^j := Nat.min_le_left _ _
      have hbc : b≤2^j := by
        dsimp [a,b]
        omega
      obtain ⟨P⟩ := ih a ha hac
      obtain ⟨Q⟩ := ih b hb hbc
      let e : Fin a ⊕ Fin b ≃ Fin k := finSumFinEquiv.trans (finCongr hab)
      exact ⟨relabelPrefix e (splitPrefix P Q)⟩

/-- Each actual color class has a nonempty prefix alphabet, from its
own finite cardinal. No partition or report is an input hypothesis. -/
theorem colorCode_exists {L : Type*} [Fintype L] (j : ℕ) (color : L → Bool)
    (hne : ∀ c : Bool, Nonempty {a : L // color a=c})
    (hcap : ∀ c : Bool, Fintype.card {a : L // color a=c}≤2^j) :
    ∃ C : ColorCode j L, C.color=color ∧
      ∀ a, ∃ d≤j, ∀ i : Fin j, C.code a i ≠ none ↔ i.val<d := by
  classical
  let e (c : Bool) := Fintype.equivFin {a : L // color a=c}
  have hp (c : Bool) : Nonempty (PrefixPartition j (Fin (Fintype.card {a : L // color a=c}))) := by
    have _ := hne c
    exact prefix_partition_exists j _ Fintype.card_pos (hcap c)
  let P (c : Bool) := Classical.choice (hp c)
  let code (a : L) := (P (color a)).code (e (color a) ⟨a,rfl⟩)
  let report (c : Bool) (x : Word j) : L := ((e c).symm ((P c).report x)).val
  have hr (c : Bool) (x : Word j) : color (report c x) = c :=
    ((e c).symm ((P c).report x)).property
  have hi (a : L) (c : Bool) (x : Word j) (hc : color a=c) :
      report c x=a ↔ Matches (code a) x := by
    subst c
    change ((e (color a)).symm ((P (color a)).report x)).val = a ↔
      Matches ((P (color a)).code (e (color a) ⟨a,rfl⟩)) x
    rw [← (P (color a)).report_iff]
    constructor
    · intro h
      have he : (e (color a)).symm ((P (color a)).report x) =
          (⟨a,rfl⟩ : {u : L // color u=color a}) := Subtype.ext h
      exact ((e (color a)).apply_symm_apply _).symm.trans (congrArg (e (color a)) he)
    · intro h
      rw [h,Equiv.symm_apply_apply]
  let C : ColorCode j L := ⟨color,code,report,hr,hi⟩
  exact ⟨C,rfl,fun a => (P (color a)).prefix_length (e (color a) ⟨a,rfl⟩)⟩

end DoubleCritical.V2.Parity
