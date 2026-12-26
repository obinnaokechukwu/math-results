module

public import AdaptiveInitReplayFiniteLaw
public import TrailingAttemptGlobalFreshness
public import TrailingAttemptSerial
public import TrailingColumnMajorCoinBijection

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder TwoTapes.AdaptiveCoin TwoTapes.AdaptiveCube

theorem trailing_actual_attempt_count_le_fuel
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (cut fuel : Nat)
    (s : TrailingState p Q Sym Cmd) (xs : List ((Nat × Nat) × Bool))
    (r : AttemptOutcome p Q Cmd Sym Reply)
    (mem : (xs,r) ∈ leaves (trailingAttemptTree M source cut fuel s)) :
    xs.length ≤ fuel := by
  induction fuel generalizing s xs r with
  | zero =>
      simp only [trailingAttemptTree, leaves, List.mem_singleton] at mem
      have hx : xs = [] := congrArg Prod.fst mem
      simp [hx]
  | succ k ih =>
      by_cases hit : s.work.header.ordinal = cut
      · simp only [trailingAttemptTree, ite_eq_left hit, leaves, List.mem_singleton] at mem
        have hx : xs = [] := congrArg Prod.fst mem
        simp [hx]
      · by_cases inside : s.work.header.ordinal < cut
        · let go : Bool → Tree (Nat × Nat) (AttemptOutcome p Q Cmd Sym Reply) := fun b =>
            match trailingStep M source (fun _ _ => b) s with
            | none => .leaf none
            | some (u, report) =>
                mapAttemptTree (Option.map (fun (finish, rs) => (finish, report :: rs)))
                  (trailingAttemptTree M source cut k u)
          have tail (b : Bool) (ys : List ((Nat × Nat) × Bool))
              (z : AttemptOutcome p Q Cmd Sym Reply) (hz : (ys,z) ∈ leaves (go b)) :
              ys.length ≤ k := by
            cases hs : trailingStep M source (fun _ _ => b) s with
            | none =>
                simp only [go, hs, leaves, List.mem_singleton] at hz
                have hy : ys = [] := congrArg Prod.fst hz
                simp [hy]
            | some out =>
                obtain ⟨u, report⟩ := out
                simp only [go, hs] at hz
                obtain ⟨w, hw⟩ := lift_mapAttemptTree_leaf _ _ _ _ hz
                exact ih u ys w hw
          by_cases ask : trailingAttemptsCoin M source s = true
          · have hmem : (xs,r) ∈ leaves (.query (pendingAddress s) (go false) (go true)) := by
              simp only [trailingAttemptTree, ite_eq_right hit, ite_eq_left inside, ask, ite_true] at mem
              change (xs,r) ∈ leaves (.query (pendingAddress s) (go false) (go true)) at mem
              exact mem
            simp only [leaves, List.mem_append, List.mem_map] at hmem
            rcases hmem with hm | hm
            · obtain ⟨⟨ys,z⟩, hz, he⟩ := hm
              cases he
              exact Nat.succ_le_succ (tail false ys z hz)
            · obtain ⟨⟨ys,z⟩, hz, he⟩ := hm
              cases he
              exact Nat.succ_le_succ (tail true ys z hz)
          · have hmem : (xs,r) ∈ leaves (go false) := by
              simp only [trailingAttemptTree, ite_eq_right hit, ite_eq_left inside, ite_eq_right ask] at mem
              change (xs,r) ∈ leaves (go false) at mem
              exact mem
            exact Nat.le_trans (tail false xs r hmem) (Nat.le_succ k)
        · simp only [trailingAttemptTree, ite_eq_right hit, ite_eq_right inside, leaves, List.mem_singleton] at mem
          have hx : xs = [] := congrArg Prod.fst mem
          simp [hx]


/-- Genuine ordinary serial vs physical column-major row assignments, with
the same original optional result on return or abort. No Mathlib measure. -/
theorem trailing_actual_original_list_outcome_count
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (cut K fuel : Nat)
    (s : TrailingState p Q Sym Cmd) (budget : s.work.header.nextCoin + fuel ≤ K)
    (accept : AttemptOutcome p Q Cmd Sym Reply → Bool) :
    countOn (fun w => accept
      (runTrailingSerialToReply M source (readAt w) cut fuel 0 s)) (words K) * 2^(cut*K) =
    countOn (fun w => accept
      (runTrailingToReply M source (fun i j => readAt w (j*cut+i)) cut fuel s))
        (words (cut*K)) * 2^K := by
  classical
  let t := trailingAttemptTree M source cut fuel s
  let index := fun a : Nat × Nat => a.2 * cut + a.1
  have fit (xs : List ((Nat × Nat) × Bool)) (r : AttemptOutcome p Q Cmd Sym Reply)
      (mem : (xs,r) ∈ leaves t) : xs.length ≤ K ∧ xs.length ≤ cut*K := by
    have hf := trailing_actual_attempt_count_le_fuel M source cut fuel s xs r mem
    have hK : xs.length ≤ K := by omega
    refine ⟨hK, ?_⟩
    by_cases pos : 0 < cut
    · exact Nat.le_trans hK (Nat.le_mul_of_pos_left _ pos)
    · have zeroCut : cut = 0 := by omega
      have cert := trailing_attempt_leaf_physical_certificate M source cut K fuel s xs r budget mem
      cases xs with
      | nil => simp
      | cons a rest =>
          have impossible := (cert.1 a (List.mem_cons_self ..)).1
          omega
  have certificate (xs : List ((Nat × Nat) × Bool)) (r : AttemptOutcome p Q Cmd Sym Reply)
      (mem : (xs,r) ∈ leaves t) :
      (∀ a ∈ xs, index a.1 < cut*K) ∧ xs.Pairwise (fun a b => index a.1 ≠ index b.1) := by
    have cert := trailing_attempt_leaf_physical_certificate M source cut K fuel s xs r budget mem
    refine ⟨?_, ?_⟩
    · intro a ha
      exact trailing_column_major_coord_lt (cert.1 a ha).1 (cert.1 a ha).2
    · apply cert.2.2.imp_of_mem
      intro a b ha hb before eq
      have ba := cert.1 a ha
      have bb := cert.1 b hb
      have pos : 0 < cut := Nat.zero_lt_of_lt ba.1
      let ia := columnMajorIndex (K := K) ⟨a.1.1,ba.1⟩ ⟨a.1.2,ba.2⟩
      let ib := columnMajorIndex (K := K) ⟨b.1.1,bb.1⟩ ⟨b.1.2,bb.2⟩
      have hi : ia = ib := by exact Fin.ext eq
      have rows : a.1.1 = b.1.1 := by
        simpa only [ia, ib, columnMajorStage_index] using
          congrArg Fin.val (congrArg (columnMajorStage pos) hi)
      have cols : a.1.2 = b.1.2 := by
        simpa only [ia, ib, columnMajorOffset_index] using
          congrArg Fin.val (congrArg (columnMajorOffset pos) hi)
      exact (physicalBefore_ne before) (Prod.ext rows cols)
  have law := replay_bounded_list_law t index K (cut*K) fit certificate accept
  have htable :
      (fun w : List Bool => accept (replay (table (fun a => readAt w (index a))) 0 t).2) =
      (fun w : List Bool => accept
        (runTrailingToReply M source (fun i j => readAt w (j*cut+i)) cut fuel s)) := by
    funext w
    have hx := trailing_attempt_tree_table M source cut (fun i j => readAt w (j*cut+i))
      fuel s 0
    change (replay (table (fun a => readAt w (index a))) 0 t).2 =
      runTrailingToReply M source (fun i j => readAt w (j*cut+i)) cut fuel s at hx
    exact congrArg accept hx
  rw [htable] at law
  simpa only [t, trailing_attempt_tree_serial] using law

end TwoTapes.TrailingInput
