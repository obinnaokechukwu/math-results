module

public import Init

@[expose] public section

namespace TwoTapes.AdaptiveCoin

/-- A bounded evaluator has already collected the deterministic observations needed to
decide whether the next physical step attempts a coin read. A sampled branch may
return a terminal state without committing a machine transition. -/
inductive Next (Addr State Result : Type) where
  | stop (result : Result)
  | silent (next : State)
  | sample (address : Addr) (onBit : Bool → State)

inductive Tree (Addr Result : Type) where
  | leaf (result : Result)
  | query (address : Addr) (zero one : Tree Addr Result)

def build (next : State → Next Addr State Result) (cap : State → Result) :
    Nat → State → Tree Addr Result
  | 0, s => .leaf (cap s)
  | k + 1, s =>
    match next s with
    | .stop r => .leaf r
    | .silent t => build next cap k t
    | .sample a f => .query a (build next cap k (f false)) (build next cap k (f true))

/-- A transcript is recorded at each attempted read, not at each committed step.
In particular, a sampled abort is a query with a terminal continuation. -/
def replay (read : Nat → Addr → Bool) (i : Nat) :
    Tree Addr Result → List (Addr × Bool) × Result
  | .leaf r => ([], r)
  | .query a l h =>
      match read i a with
      | false =>
          let p := replay read (i + 1) l
          ((a, false) :: p.1, p.2)
      | true =>
          let p := replay read (i + 1) h
          ((a, true) :: p.1, p.2)

/-- List all leaf transcripts, including the two leaves of a sampled abort
even if those leaves have the same result. -/
def leaves : Tree Addr Result → List (List (Addr × Bool) × Result)
  | .leaf r => [([], r)]
  | .query a l h =>
      (leaves l).map (fun p => ((a, false) :: p.1, p.2)) ++
      (leaves h).map (fun p => ((a, true) :: p.1, p.2))

def agrees (read : Nat → Addr → Bool) : Nat → List (Addr × Bool) → Prop
  | _, [] => True
  | i, (a, b) :: xs => read i a = b ∧ agrees read (i + 1) xs

theorem leaf_cylinder (read : Nat → Addr → Bool) (t : Tree Addr Result)
    (i : Nat) (xs : List (Addr × Bool)) (r : Result)
    (member : (xs, r) ∈ leaves t) :
    replay read i t = (xs, r) ↔ agrees read i xs := by
  induction t generalizing i xs r with
  | leaf r₀ =>
      simp [leaves] at member
      rcases member with ⟨rfl, rfl⟩
      simp [replay, agrees]
  | query a l h ihL ihH =>
      simp only [leaves, List.mem_append, List.mem_map] at member
      rcases member with hm | hm
      · obtain ⟨⟨ys, s⟩, hs, hp⟩ := hm
        cases hp
        have good := ihL (i + 1) ys s hs
        cases hb : read i a with
        | false =>
            cases hl : replay read (i + 1) l with
            | mk ls answer =>
                rw [hl] at good
                simpa [replay, agrees, hb, hl] using good
        | true => simp [replay, agrees, hb]
      · obtain ⟨⟨ys, s⟩, hs, hp⟩ := hm
        cases hp
        have good := ihH (i + 1) ys s hs
        cases hb : read i a with
        | false => simp [replay, agrees, hb]
        | true =>
            cases hh : replay read (i + 1) h with
            | mk ls answer =>
                rw [hh] at good
                simpa [replay, agrees, hb, hh] using good

theorem replay_member (read : Nat → Addr → Bool) (t : Tree Addr Result) (i : Nat) :
    replay read i t ∈ leaves t := by
  induction t generalizing i with
  | leaf r => simp [replay, leaves]
  | query a l h ihL ihH =>
      simp only [leaves, List.mem_append, List.mem_map]
      cases hb : read i a
      · exact Or.inl ⟨replay read (i + 1) l, ihL (i + 1), by simp [replay, hb]⟩
      · exact Or.inr ⟨replay read (i + 1) h, ihH (i + 1), by simp [replay, hb]⟩

def serial (stream : Nat → Bool) : Nat → Addr → Bool := fun i _ => stream i
def table (cells : Addr → Bool) : Nat → Addr → Bool := fun _ a => cells a

/-- Exact same path and full result iff the row-table agrees at the actually
attempted addresses. No address independence, uniqueness, or count is assumed here. -/
theorem same_replay_iff (t : Tree Addr Result) (s : Nat → Bool) (c : Addr → Bool) :
    replay (table c) 0 t = replay (serial s) 0 t ↔
      agrees (table c) 0 (replay (serial s) 0 t).1 := by
  have mem := replay_member (serial s) t 0
  generalize h : replay (serial s) 0 t = p at mem ⊢
  rcases p with ⟨xs, r⟩
  exact leaf_cylinder (table c) t 0 xs r mem

theorem build_leaf_bound (next : State → Next Addr State Result)
    (cap : State → Result) (k : Nat) (s : State) (xs : List (Addr × Bool)) (r : Result)
    (member : (xs, r) ∈ leaves (build next cap k s)) : xs.length ≤ k := by
  induction k generalizing s xs r with
  | zero =>
      simp [build, leaves] at member
      rcases member with ⟨rfl, _⟩
      exact Nat.le_refl _
  | succ k ih =>
      cases hn : next s with
      | stop r₀ =>
          simp [build, hn, leaves] at member
          rcases member with ⟨rfl, _⟩
          exact Nat.zero_le _
      | silent u =>
          exact Nat.le_trans (ih u xs r (by simpa [build, hn] using member))
            (Nat.le_succ k)
      | sample a f =>
          simp only [build, hn, leaves, List.mem_append, List.mem_map] at member
          rcases member with hm | hm
          · obtain ⟨⟨ys, q⟩, hs, hp⟩ := hm
            cases hp
            exact Nat.succ_le_succ (ih (f false) ys q hs)
          · obtain ⟨⟨ys, q⟩, hs, hp⟩ := hm
            cases hp
            exact Nat.succ_le_succ (ih (f true) ys q hs)

end TwoTapes.AdaptiveCoin
