module

public import DoubleCritical.CubeSchedule

/-! # Simultaneous reserved-line scheduling
The request list is arbitrary, including repeated directions. A fresh line
is chosen at each step, preserving disjointness with all prior choices.
The remaining point cells are then exactly the words not on a reserved line. -/

@[expose] public section

namespace DoubleCritical.Cube

def lineDisjoint {n : ℕ} (s t : LineSpec n) : Prop :=
  Disjoint (line s.1 s.2) (line t.1 t.2)

theorem lineDisjoint_symm {n : ℕ} {s t : LineSpec n} :
    lineDisjoint s t → lineDisjoint t s := by
  rintro h ⟨x, hx, hy⟩
  exact h ⟨x, hy, hx⟩

/-- The strict bound controls the total requested directions and existing
reservations, not only the maximum number in one direction. -/
theorem reserve_lines_aux {n : ℕ} (dirs : List (Fin n)) (old : List (LineSpec n))
    (hbound : 2 * (old.length + dirs.length) < 2 ^ (n - 1)) :
    ∃ new : List (LineSpec n),
      List.Forall₂ (fun i s => s.1 = i) dirs new ∧
      new.Pairwise lineDisjoint ∧
      ∀ s ∈ new, ∀ t ∈ old, lineDisjoint s t := by
  induction dirs generalizing old with
  | nil => exact ⟨[], List.Forall₂.nil, List.Pairwise.nil, by simp⟩
  | cons i dirs ih =>
    have hb : 2 * old.length < 2 ^ (n - 1) := by
      simp only [List.length_cons] at hbound
      omega
    obtain ⟨x, hx⟩ := exists_fresh_line i old hb
    let s : LineSpec n := (i, x)
    have hn : 2 * ((s :: old).length + dirs.length) < 2 ^ (n - 1) := by
      simp only [List.length_cons] at *
      omega
    obtain ⟨rest, hrest, hpair, hold⟩ := ih (s :: old) hn
    refine ⟨s :: rest, List.Forall₂.cons rfl hrest, ?_, ?_⟩
    · apply List.Pairwise.cons
      · intro t ht
        exact lineDisjoint_symm (hold t ht s (by simp))
      · exact hpair
    · intro t ht r hr
      rcases List.mem_cons.mp ht with he | hm
      · subst t
        exact hx r hr
      · exact hold t hm r (List.mem_cons_of_mem _ hr)

theorem reserve_lines {n : ℕ} (dirs : List (Fin n))
    (hbound : 2 * dirs.length < 2 ^ (n - 1)) :
    ∃ reserved : List (LineSpec n),
      List.Forall₂ (fun i s => s.1 = i) dirs reserved ∧
      reserved.Pairwise lineDisjoint := by
  obtain ⟨rs, hd, hp, _⟩ := reserve_lines_aux dirs [] (by simpa using hbound)
  exact ⟨rs, hd, hp⟩

def pointOutside {n : ℕ} (rs : List (LineSpec n)) (x : Word n) : Prop :=
  ∀ s ∈ rs, ¬ Matches (line s.1 s.2) x

/-- Every word has either a reserved line cell or an outside singleton.
The two cases are disjoint, and distinct allocated line cells themselves
are disjoint by the scheduling theorem. -/
theorem line_or_point {n : ℕ} (rs : List (LineSpec n)) (x : Word n) :
    (∃ s ∈ rs, Matches (line s.1 s.2) x) ∨ pointOutside rs x := by
  classical
  by_cases h : ∃ s ∈ rs, Matches (line s.1 s.2) x
  · exact Or.inl h
  · exact Or.inr (fun s hs hm => h ⟨s, hs, hm⟩)

theorem outside_point_disjoint_line {n : ℕ} (rs : List (LineSpec n))
    (x : Word n) (hx : pointOutside rs x) (s : LineSpec n) (hs : s ∈ rs) :
    Disjoint (point x) (line s.1 s.2) := by
  rintro ⟨y, hy, hz⟩
  have he := (matches_point_iff x y).mp hy
  subst y
  exact hx s hs hz

theorem distinct_points_disjoint {n : ℕ} {x y : Word n} (h : x ≠ y) :
    Disjoint (point x) (point y) := by
  rintro ⟨z, hx, hy⟩
  exact h (((matches_point_iff x z).mp hx).symm.trans ((matches_point_iff y z).mp hy))

end DoubleCritical.Cube
