module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

/-! # Restoring a special level to size p with a prescribed marked trace.
At most h unmarked vertices are changed. An arbitrary set of previously
used adjustment vertices is forbidden; the input cardinality inequalities
guarantee fresh additions or removals without any enumeration of all levels. -/

@[expose] public section

namespace DoubleCritical.MarkedAdjustment

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- One adjusted level, with explicit unmarked change set. -/
structure Adjusted (S M T U : Finset V) (p h : ℕ) where
  level : Finset V
  changed : Finset V
  size : level.card=p
  trace : level ∩ M=T
  changedBound : changed.card≤h
  changedUnmarked : Disjoint changed M
  fresh : Disjoint changed U
  untouched : ∀ x, x∉M → x∉changed → (x∈level ↔ x∈S)

/-- A marked trace changes a level's size by no more than h. -/
theorem restore_one (S M T U : Finset V) (p h : ℕ)
    (hS : S.card=p) (hT : T⊆M) (hM : M.card≤h)
    (hfresh : U.card+2*h≤p) (hroom : 2*p≤Fintype.card V) :
    Nonempty (Adjusted S M T U p h) := by
  classical
  let base := (S \ M) ∪ T
  have hd : Disjoint (S \ M) T := Finset.disjoint_left.mpr
    (fun _ hx ht => (Finset.mem_sdiff.mp hx).2 (hT ht))
  have hbase : base.card=(S \ M).card+T.card := Finset.card_union_of_disjoint hd
  have hcount := Finset.card_le_card_sdiff_add_card (s:=S) (t:=M)
  have hSm : (S \ M).card≤S.card := Finset.card_le_card Finset.sdiff_subset
  have hTm : T.card≤M.card := Finset.card_le_card hT
  have htrace (x : V) (hx : x∈M) : x∈base ↔ x∈T := by
    constructor
    · intro hb
      rcases Finset.mem_union.mp hb with h | h
      · exact ((Finset.mem_sdiff.mp h).2 hx).elim
      · exact h
    · exact Finset.mem_union_right _
  have hbaseOrd (x : V) (hx : x∉M) : x∈base ↔ x∈S := by
    constructor
    · intro hb
      rcases Finset.mem_union.mp hb with h | h
      · exact (Finset.mem_sdiff.mp h).1
      · exact (hx (hT h)).elim
    · intro h
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,hx⟩)
  by_cases hlarge : p≤base.card
  · let A := (S \ M) \ U
    have hA := Finset.card_le_card_sdiff_add_card (s:=S \ M) (t:=U)
    have hk : base.card-p≤A.card := by
      change base.card-p≤((S \ M) \ U).card
      omega
    obtain ⟨R,hRA,hR⟩ := Finset.exists_subset_card_eq hk
    have hRB : R⊆base := fun x hx => Finset.mem_union_left _ (Finset.mem_sdiff.mp (hRA hx)).1
    refine ⟨{
      level := base \ R,
      changed := R,
      size := ?_,
      trace := ?_,
      changedBound := ?_,
      changedUnmarked := ?_,
      fresh := ?_,
      untouched := ?_ }⟩
    · rw [Finset.card_sdiff_of_subset hRB,hR]
      omega
    · ext x
      constructor
      · intro hx
        exact (htrace x (Finset.mem_inter.mp hx).2).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1
      · intro ht
        have hm := hT ht
        refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(htrace x hm).mpr ht,?_⟩,hm⟩
        intro hr
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRA hr)).1).2 hm
    · omega
    · exact Finset.disjoint_left.mpr (fun _ hr hm =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRA hr)).1).2 hm)
    · exact Finset.disjoint_left.mpr (fun _ hr hu => (Finset.mem_sdiff.mp (hRA hr)).2 hu)
    · intro x hx hR'
      simpa [Finset.mem_sdiff,hR'] using hbaseOrd x hx
  · let A := ((Finset.univ \ S) \ M) \ U
    have h₁ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at h₁
    have h₂ := Finset.card_le_card_sdiff_add_card (s:=Finset.univ \ S) (t:=M)
    have h₃ := Finset.card_le_card_sdiff_add_card (s:=(Finset.univ \ S) \ M) (t:=U)
    have hk : p-base.card≤A.card := by
      change p-base.card≤(((Finset.univ \ S) \ M) \ U).card
      omega
    obtain ⟨R,hRA,hR⟩ := Finset.exists_subset_card_eq hk
    have hRbase : Disjoint base R := by
      apply Finset.disjoint_left.mpr
      intro x hb hr
      have ha := hRA hr
      have hm := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).2
      have hs := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1).2
      exact hs ((hbaseOrd x hm).mp hb)
    refine ⟨{
      level := base ∪ R,
      changed := R,
      size := ?_,
      trace := ?_,
      changedBound := ?_,
      changedUnmarked := ?_,
      fresh := ?_,
      untouched := ?_ }⟩
    · rw [Finset.card_union_of_disjoint hRbase,hR]
      omega
    · ext x
      constructor
      · intro hx
        obtain ⟨hv,hm⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp hv with hv | hr
        · exact (htrace x hm).mp hv
        · exact ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRA hr)).1).2 hm).elim
      · intro ht
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((htrace x (hT ht)).mpr ht),hT ht⟩
    · omega
    · exact Finset.disjoint_left.mpr (fun _ hr hm =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRA hr)).1).2 hm)
    · exact Finset.disjoint_left.mpr (fun _ hr hu => (Finset.mem_sdiff.mp (hRA hr)).2 hu)
    · intro x hx hr
      simpa [Finset.mem_union,hr] using hbaseOrd x hx

end DoubleCritical.MarkedAdjustment
