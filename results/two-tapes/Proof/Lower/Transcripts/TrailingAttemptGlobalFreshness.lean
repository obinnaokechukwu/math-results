module

public import TrailingAttemptTree
public import TrailingAttemptFrontier

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.AdaptiveCoin

/-- Mapping capped outcomes leaves every physical request and transcript unchanged. -/
theorem leaves_mapAttemptTree (f : X → Y) (t : Tree Addr X) :
    leaves (mapAttemptTree f t) = (leaves t).map (fun p => (p.1, f p.2)) := by
  induction t with
  | leaf x => rfl
  | query a l h ihL ihH =>
      simp [mapAttemptTree, leaves, ihL, ihH, List.map_map, List.map_append, Function.comp_def]

theorem lift_mapAttemptTree_leaf (f : X → Y) (t : Tree Addr X)
    (xs : List (Addr × Bool)) (r : Y) (hr : (xs, r) ∈ leaves (mapAttemptTree f t)) :
    ∃ x : X, (xs, x) ∈ leaves t := by
  rw [leaves_mapAttemptTree] at hr
  obtain ⟨⟨ys, x⟩, hm, he⟩ := List.mem_map.mp hr
  have hys : ys = xs := congrArg Prod.fst he
  subst ys
  exact ⟨x, hm⟩

def physicalBefore (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

def physicalAtMost (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2

theorem physicalBefore_atMost_trans {a b c : Nat × Nat}
    (h : physicalBefore a b) (g : physicalAtMost b c) : physicalBefore a c := by
  rcases h with h | ⟨r, h⟩ <;> rcases g with g | ⟨s, g⟩ <;> unfold physicalBefore
  · exact Or.inl (Nat.lt_trans h g)
  · exact Or.inl (s ▸ h)
  · exact Or.inl (r.symm ▸ g)
  · exact Or.inr ⟨r.trans s, Nat.lt_of_lt_of_le h g⟩

theorem physicalAtMost_trans {a b c : Nat × Nat}
    (h : physicalAtMost a b) (g : physicalAtMost b c) : physicalAtMost a c := by
  rcases h with h | ⟨r, h⟩ <;> rcases g with g | ⟨s, g⟩ <;> unfold physicalAtMost
  · exact Or.inl (Nat.lt_trans h g)
  · exact Or.inl (s ▸ h)
  · exact Or.inl (r.symm ▸ g)
  · exact Or.inr ⟨r.trans s, Nat.le_trans h g⟩

theorem physicalBefore_ne {a b : Nat × Nat} (h : physicalBefore a b) : a ≠ b := by
  intro he
  subst b
  rcases h with h | ⟨_, h⟩ <;> exact Nat.lt_irrefl _ h


open TwoTapes.StagedDecoder

abbrev pendingAddress {p : Nat} {Q Cmd Sym : Type} (s : TrailingState p Q Sym Cmd) :
    Nat × Nat := (s.work.header.ordinal, s.work.header.nextCoin)

/-- All three invariants are about attempted coin addresses, even on failed runs. -/
def AttemptLeafOK (cut K : Nat) (front : Nat × Nat)
    (xs : List ((Nat × Nat) × Bool)) : Prop :=
  (∀ x ∈ xs, x.1.1 < cut ∧ x.1.2 < K) ∧
  (∀ x ∈ xs, physicalAtMost front x.1) ∧
  xs.Pairwise (fun x y => physicalBefore x.1 y.1)

private theorem attemptLeafOK_nil (cut K : Nat) (front : Nat × Nat) :
    AttemptLeafOK cut K front [] := by
  simp [AttemptLeafOK]

private theorem attemptLeafOK_weaken {cut K : Nat} {front next : Nat × Nat}
    {xs : List ((Nat × Nat) × Bool)} (mono : physicalAtMost front next)
    (old : AttemptLeafOK cut K next xs) : AttemptLeafOK cut K front xs :=
  ⟨old.1, fun x hx => physicalAtMost_trans mono (old.2.1 x hx), old.2.2⟩

private theorem attemptLeafOK_cons {cut K : Nat} {front next : Nat × Nat} {b : Bool}
    {xs : List ((Nat × Nat) × Bool)} (strict : ∀ x ∈ xs, physicalBefore front x.1)
    (inBox : front.1 < cut ∧ front.2 < K) (old : AttemptLeafOK cut K next xs) :
    AttemptLeafOK cut K front ((front,b) :: xs) := by
  refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨strict, old.2.2⟩⟩
  · intro x hx
    rcases List.mem_cons.mp hx with he | hx
    · subst x
      exact inBox
    · exact old.1 x hx
  · intro x hx
    rcases List.mem_cons.mp hx with he | hx
    · subst x
      exact Or.inr ⟨rfl, Nat.le_refl _⟩
    · rcases strict x hx with h | ⟨h₁,h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨h₁, Nat.le_of_lt h₂⟩

private theorem step_frontier_mono {a b : Nat × Nat} {q : Nat}
    (h : a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 + q ≤ b.2) : physicalAtMost a b := by
  rcases h with h | ⟨he, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨he, by omega⟩

private theorem step_frontier_strict {a b : Nat × Nat}
    (h : a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 + 1 ≤ b.2) : physicalBefore a b := by
  rcases h with h | ⟨he, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨he, by omega⟩

theorem trailing_attempt_leaf_physical_certificate
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (cut K fuel : Nat)
    (s : TrailingState p Q Sym Cmd) (xs : List ((Nat × Nat) × Bool))
    (r : AttemptOutcome p Q Cmd Sym Reply)
    (budget : s.work.header.nextCoin + fuel ≤ K)
    (mem : (xs,r) ∈ leaves (trailingAttemptTree M source cut fuel s)) :
    AttemptLeafOK cut K (pendingAddress s) xs := by
  induction fuel generalizing s xs r with
  | zero =>
      simp only [trailingAttemptTree, leaves, List.mem_singleton] at mem
      have hx : xs = [] := congrArg Prod.fst mem
      subst xs
      exact attemptLeafOK_nil _ _ _
  | succ k ih =>
      by_cases hit : s.work.header.ordinal = cut
      · simp only [trailingAttemptTree, ite_eq_left hit, leaves, List.mem_singleton] at mem
        have hx : xs = [] := congrArg Prod.fst mem
        subst xs
        exact attemptLeafOK_nil _ _ _
      · by_cases inside : s.work.header.ordinal < cut
        · let go : Bool → Tree (Nat × Nat) (AttemptOutcome p Q Cmd Sym Reply) := fun b =>
            match trailingStep M source (fun _ _ => b) s with
            | none => .leaf none
            | some (u, report) =>
                mapAttemptTree (Option.map (fun (finish, rs) => (finish, report :: rs)))
                  (trailingAttemptTree M source cut k u)
          have branch (b : Bool) (ys : List ((Nat × Nat) × Bool))
              (z : AttemptOutcome p Q Cmd Sym Reply) (hz : (ys,z) ∈ leaves (go b)) :
              AttemptLeafOK cut K (pendingAddress s) ys ∧
              (trailingAttemptsCoin M source s = true →
                ∀ x ∈ ys, physicalBefore (pendingAddress s) x.1) := by
            cases hs : trailingStep M source (fun _ _ => b) s with
            | none =>
                simp only [go, hs, leaves, List.mem_singleton] at hz
                have hy : ys = [] := congrArg Prod.fst hz
                subst ys
                exact ⟨attemptLeafOK_nil _ _ _, by simp⟩
            | some out =>
                obtain ⟨u, report⟩ := out
                simp only [go, hs] at hz
                obtain ⟨w, hw⟩ := lift_mapAttemptTree_leaf _ _ _ _ hz
                obtain ⟨hslot, hlex⟩ := trailing_attempt_step_frontier M source _ hs
                have bu : u.work.header.nextCoin + k ≤ K := by omega
                have hu := ih u ys w bu hw
                refine ⟨attemptLeafOK_weaken (step_frontier_mono hlex) hu, ?_⟩
                intro ask x hx
                have hl : physicalBefore (pendingAddress s) (pendingAddress u) :=
                  step_frontier_strict (by simpa only [ask, ite_true] using hlex)
                exact physicalBefore_atMost_trans hl (hu.2.1 x hx)
          by_cases ask : trailingAttemptsCoin M source s = true
          · have hmem : (xs,r) ∈ leaves (.query (pendingAddress s) (go false) (go true)) := by
              simp only [trailingAttemptTree, ite_eq_right hit, ite_eq_left inside, ask, ite_true] at mem
              change (xs,r) ∈ leaves (.query (pendingAddress s) (go false) (go true)) at mem
              exact mem
            simp only [leaves, List.mem_append, List.mem_map] at hmem
            have inBox : (pendingAddress s).1 < cut ∧ (pendingAddress s).2 < K := by
              refine ⟨inside, ?_⟩
              change s.work.header.nextCoin < K
              omega
            rcases hmem with hm | hm
            · obtain ⟨⟨ys,z⟩, hz, he⟩ := hm
              cases he
              obtain ⟨hok,hstrict⟩ := branch false ys z hz
              exact attemptLeafOK_cons (hstrict ask) inBox hok
            · obtain ⟨⟨ys,z⟩, hz, he⟩ := hm
              cases he
              obtain ⟨hok,hstrict⟩ := branch true ys z hz
              exact attemptLeafOK_cons (hstrict ask) inBox hok
          · have hmem : (xs,r) ∈ leaves (go false) := by
              simp only [trailingAttemptTree, ite_eq_right hit, ite_eq_left inside, ite_eq_right ask] at mem
              change (xs,r) ∈ leaves (go false) at mem
              exact mem
            exact (branch false xs r hmem).1
        · simp only [trailingAttemptTree, ite_eq_right hit, ite_eq_right inside, leaves, List.mem_singleton] at mem
          have hx : xs = [] := congrArg Prod.fst mem
          subst xs
          exact attemptLeafOK_nil _ _ _

end TwoTapes.TrailingInput
