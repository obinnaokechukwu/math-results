module

public import AdaptiveInitCubeMaskSemantics
public import AdaptiveInitFiniteOutcomeListLaw
public import AdaptiveCoinTreeCore

@[expose] public section

namespace TwoTapes.AdaptiveCube
open TwoTapes.AdaptiveCoin

def serialPositions {Addr : Type} : Nat → List (Addr × Bool) → List (Nat × Bool)
  | _, [] => []
  | i, (_,b)::xs => (i,b)::serialPositions (i+1) xs

theorem serialPositions_length {Addr : Type} (i : Nat) (xs : List (Addr × Bool)) :
    (serialPositions i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => cases a; simp [serialPositions, ih]

theorem serialPositions_range {Addr : Type} (i : Nat) (xs : List (Addr × Bool))
    (a : Nat × Bool) (ha : a ∈ serialPositions i xs) :
    i ≤ a.1 ∧ a.1 < i + xs.length := by
  induction xs generalizing i with
  | nil => simp [serialPositions] at ha
  | cons x xs ih =>
      rcases x with ⟨_,b⟩
      rcases List.mem_cons.mp ha with h | h
      · subst a
        simp
      · have rr := ih (i+1) h
        simp only [List.length_cons]
        omega

theorem serialPositions_distinct {Addr : Type} (i : Nat) (xs : List (Addr × Bool)) :
    (serialPositions i xs).Pairwise (fun a b => a.1 ≠ b.1) := by
  induction xs generalizing i with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
      cases a
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih (i+1)⟩
      intro z hz he
      have h := (serialPositions_range (i+1) xs z hz).1
      omega

theorem serial_agrees_positions {Addr : Type} (w : List Bool) (i : Nat)
    (xs : List (Addr × Bool)) :
    agrees (serial (readAt w)) i xs ↔
      ∀ a ∈ serialPositions i xs, readAt w a.1 = a.2 := by
  induction xs generalizing i with
  | nil => simp [agrees, serialPositions]
  | cons a xs ih => cases a; simp [agrees, serial, serialPositions, ih]

theorem table_agrees_positions {Addr : Type} (w : List Bool)
    (index : Addr → Nat) (i : Nat) (xs : List (Addr × Bool)) :
    agrees (table (fun a => readAt w (index a))) i xs ↔
      ∀ a ∈ xs.map (fun a => (index a.1,a.2)), readAt w a.1 = a.2 := by
  induction xs generalizing i with
  | nil => simp [agrees]
  | cons a xs ih => cases a; simp [agrees, table, ih]

theorem serial_leaf_list_count {Addr Result : Type} [DecidableEq Addr] [DecidableEq Result]
    (t : Tree Addr Result) (n : Nat) (xs : List (Addr × Bool)) (r : Result)
    (mem : (xs,r) ∈ leaves t) (fit : xs.length ≤ n) :
    countOn (fun w => decide (replay (serial (readAt w)) 0 t = (xs,r))) (words n) =
      2^(n-xs.length) := by
  unfold countOn
  have h := exact_position_filter_count n (serialPositions 0 xs)
    (fun a ha => Nat.lt_of_lt_of_le (by
      simpa using (serialPositions_range 0 xs a ha).2) fit)
    (serialPositions_distinct 0 xs)
    (fun w => decide (replay (serial (readAt w)) 0 t = (xs,r)))
    (fun w _ => by
      simp only [decide_eq_true_eq]
      exact (leaf_cylinder _ t 0 xs r mem).trans (serial_agrees_positions w 0 xs))
  simpa only [serialPositions_length] using h

theorem table_leaf_list_count {Addr Result : Type} [DecidableEq Addr] [DecidableEq Result]
    (t : Tree Addr Result) (index : Addr → Nat) (n : Nat) (xs : List (Addr × Bool)) (r : Result)
    (mem : (xs,r) ∈ leaves t)
    (inside : ∀ a ∈ xs, index a.1 < n)
    (unique : xs.Pairwise (fun a b => index a.1 ≠ index b.1)) :
    countOn (fun w => decide (replay (table (fun a => readAt w (index a))) 0 t = (xs,r)))
      (words n) = 2^(n-xs.length) := by
  unfold countOn
  have h := exact_position_filter_count n (xs.map (fun a => (index a.1,a.2)))
    (by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact inside a ha)
    (List.pairwise_map.mpr unique)
    (fun w => decide (replay (table (fun a => readAt w (index a))) 0 t = (xs,r)))
    (fun w _ => by
      simp only [decide_eq_true_eq]
      exact (leaf_cylinder _ t 0 xs r mem).trans (table_agrees_positions w index 0 xs))
  simpa only [List.length_map] using h

private theorem nodup_prefix {Addr Result : Type} (a : Addr) (b : Bool)
    (l : List (List (Addr × Bool) × Result)) (h : l.Nodup) :
    (l.map fun p => ((a,b)::p.1,p.2)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply h.imp
  intro x y different eq
  apply different
  apply Prod.ext
  · exact (List.cons.inj (congrArg Prod.fst eq)).2
  · have hh := congrArg (fun p : List (Addr × Bool) × Result => p.2) eq
    exact hh

theorem replay_leaves_nodup {Addr Result : Type} (t : Tree Addr Result) : (leaves t).Nodup := by
  induction t with
  | leaf r => simp [leaves]
  | query a l h ihL ihH =>
      simp only [leaves, List.nodup_append]
      refine ⟨nodup_prefix a false _ ihL, nodup_prefix a true _ ihH, ?_⟩
      intro x hx y hy hxy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      have bad := congrArg Prod.snd (List.cons.inj (congrArg Prod.fst hxy)).1
      contradiction

/-- Exact normalized finite law for arbitrary predicates of the original output
component. Both executions use the same decision tree but need not agree at
the same raw random word. -/
theorem replay_bounded_list_law {Addr Result : Type} [DecidableEq Addr] [DecidableEq Result]
    (t : Tree Addr Result) (index : Addr → Nat) (n m : Nat)
    (fit : ∀ xs r, (xs,r) ∈ leaves t → xs.length ≤ n ∧ xs.length ≤ m)
    (certificate : ∀ xs r, (xs,r) ∈ leaves t →
      (∀ a ∈ xs, index a.1 < m) ∧ xs.Pairwise (fun a b => index a.1 ≠ index b.1))
    (accept : Result → Bool) :
    countOn (fun w => accept (replay (serial (readAt w)) 0 t).2) (words n) * 2^m =
    countOn (fun w => accept (replay (table (fun a => readAt w (index a))) 0 t).2)
      (words m) * 2^n := by
  let left := fun w : List Bool => replay (serial (readAt w)) 0 t
  let right := fun w : List Bool => replay (table (fun a => readAt w (index a))) 0 t
  let acceptLeaf := fun p : List (Addr × Bool) × Result => accept p.2
  have counts (z : List (Addr × Bool) × Result) (hz : z ∈ leaves t) :
      countOn (fun w => decide (left w = z)) (words n) * 2^m =
        countOn (fun w => decide (right w = z)) (words m) * 2^n := by
    obtain ⟨xs,r⟩ := z
    have fits := fit xs r hz
    have cert := certificate xs r hz
    change countOn (fun w => decide (replay (serial (readAt w)) 0 t = (xs,r))) (words n) * 2^m =
      countOn (fun w => decide (replay (table (fun a => readAt w (index a))) 0 t = (xs,r)))
        (words m) * 2^n
    rw [serial_leaf_list_count t n xs r hz fits.1,
      table_leaf_list_count t index m xs r hz cert.1 cert.2]
    exact normalized_cube_power fits.1 fits.2
  have laws := normalized_list_outcome_count left right (words n) (words m) (leaves t)
    (replay_leaves_nodup t) (2^n) (2^m) counts acceptLeaf
  rw [counted_accept_covered left acceptLeaf (leaves t) (words n) (fun _ _ => replay_member _ _ _),
    counted_accept_covered right acceptLeaf (leaves t) (words m) (fun _ _ => replay_member _ _ _)] at laws
  exact laws

end TwoTapes.AdaptiveCube
