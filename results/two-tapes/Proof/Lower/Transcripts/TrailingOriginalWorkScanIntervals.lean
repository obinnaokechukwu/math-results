module

public import TrailingOriginalWorkHeadDistance

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- The per-tape set of literal pre-move scans in the report list. -/
def trailingOriginalScannedCoordinate {p : Nat} {Cmd Reply : Type}
    (rows : List (TrailingReport p Cmd Reply)) (i : Fin p) (z : Int) : Prop :=
  ∃ report ∈ rows, report.workHeadsBefore i = z

private theorem original_scanned_coordinate_cons {p : Nat} {Cmd Reply : Type}
    (head : TrailingReport p Cmd Reply) (tail : List (TrailingReport p Cmd Reply)) (i : Fin p) (z : Int) :
    trailingOriginalScannedCoordinate (head :: tail) i z ↔
      head.workHeadsBefore i = z ∨ trailingOriginalScannedCoordinate tail i z := by
  constructor
  · rintro ⟨report, included, scanned⟩
    rcases List.mem_cons.mp included with hk | hk
    · subst report
      exact Or.inl scanned
    · exact Or.inr ⟨report, hk, scanned⟩
  · intro h
    rcases h with first | ⟨report, later, atCell⟩
    · exact ⟨head, List.mem_cons_self, first⟩
    · exact ⟨report, List.mem_cons_of_mem head later, atCell⟩

private theorem original_single_neighbor_keeps_integer_interval (head next : Int) (S : Int → Prop)
    (connected : head - 1 ≤ next ∧ next ≤ head + 1) (nextSeen : S next)
    (noGaps : ∀ x y z : Int, S x → S y → x ≤ z → z ≤ y → S z) :
    ∀ x y z : Int, (head = x ∨ S x) → (head = y ∨ S y) → x ≤ z → z ≤ y → head = z ∨ S z := by
  intro x y z hx hy lo hi
  by_cases atHead : head = z
  · exact Or.inl atHead
  · apply Or.inr
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · omega
    · exact noGaps next y z nextSeen hy (by omega) hi
    · exact noGaps x next z hx nextSeen lo (by omega)
    · exact noGaps x y z hx hy lo hi

/-- In a genuine bounded original run the scans of any one work tape
give one integer interval with no holes, or the empty set. This is a
pre-move scan property, not a claim about every reached final head. -/
theorem trailing_original_actual_scans_have_no_integer_gap
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut fuel : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins cut fuel start = some (finish, rows)) :
    ∀ i : Fin p,
      (rows ≠ [] → trailingOriginalScannedCoordinate rows i (start.work.header.heads i)) ∧
      ∀ x y z : Int, trailingOriginalScannedCoordinate rows i x →
        trailingOriginalScannedCoordinate rows i y → x ≤ z → z ≤ y →
        trailingOriginalScannedCoordinate rows i z := by
  have empty (s : TrailingState p Q Sym Cmd) (rs : List (TrailingReport p Cmd Reply))
      (rowsEq : rs = []) :
      ∀ i : Fin p,
        (rs ≠ [] → trailingOriginalScannedCoordinate rs i (s.work.header.heads i)) ∧
        ∀ x y z : Int, trailingOriginalScannedCoordinate rs i x →
          trailingOriginalScannedCoordinate rs i y → x ≤ z → z ≤ y →
          trailingOriginalScannedCoordinate rs i z := by
    subst rs
    simp [trailingOriginalScannedCoordinate]
  have stop (K : Nat) (s f : TrailingState p Q Sym Cmd) (rs : List (TrailingReport p Cmd Reply))
      (atCut : s.work.header.ordinal = cut)
      (seen : runTrailingToReply M source coins cut K s = some (f, rs)) : rs = [] := by
    have result : some (s, []) = some (f, rs) := by
      cases K <;> simpa [runTrailingToReply, atCut] using seen
    exact (congrArg Prod.snd (Option.some.inj result)).symm
  induction fuel generalizing start finish rows with
  | zero =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact empty start rows (stop 0 start finish rows atCut observed)
    · simp [runTrailingToReply, atCut] at observed
  | succ fuel ih =>
    by_cases atCut : start.work.header.ordinal = cut
    · exact empty start rows (stop (fuel + 1) start finish rows atCut observed)
    · by_cases below : start.work.header.ordinal < cut
      · cases physical : trailingStep M source coins start with
        | none => simp [runTrailingToReply, atCut, below, physical] at observed
        | some tick =>
          obtain ⟨next, head⟩ := tick
          cases rest : runTrailingToReply M source coins cut fuel next with
          | none => simp [runTrailingToReply, atCut, below, physical, rest] at observed
          | some result =>
            obtain ⟨last, tail⟩ := result
            have exactRows : some (last, head :: tail) = some (finish, rows) := by
              simpa [runTrailingToReply, atCut, below, physical, rest] using observed
            have rowsEq : head :: tail = rows := congrArg Prod.snd (Option.some.inj exactRows)
            subst rows
            have facts := trailing_original_step_scans_and_unit_work_motion M source coins physical
            intro i
            have realHead : head.workHeadsBefore i = start.work.header.heads i := congrFun facts.1 i
            refine ⟨fun _ => ⟨head, List.mem_cons_self, realHead⟩, ?_⟩
            intro x y z hx hy lo hi
            have h1 := (original_scanned_coordinate_cons head tail i x).mp hx
            have h2 := (original_scanned_coordinate_cons head tail i y).mp hy
            apply (original_scanned_coordinate_cons head tail i z).mpr
            by_cases nil : tail = []
            · have hx' : head.workHeadsBefore i = x := by
                simpa [nil, trailingOriginalScannedCoordinate] using h1
              have hy' : head.workHeadsBefore i = y := by
                simpa [nil, trailingOriginalScannedCoordinate] using h2
              exact Or.inl (by omega)
            · have inner := ih (start := next) (finish := last) (rows := tail) rest i
              have adjacent : head.workHeadsBefore i - 1 ≤ next.work.header.heads i ∧
                  next.work.header.heads i ≤ head.workHeadsBefore i + 1 := by
                rw [realHead]
                exact facts.2.2.1 i
              exact original_single_neighbor_keeps_integer_interval (head.workHeadsBefore i)
                (next.work.header.heads i) (trailingOriginalScannedCoordinate tail i)
                adjacent (inner.1 nil) inner.2 x y z h1 h2 lo hi
      · simp [runTrailingToReply, atCut, below] at observed

end TwoTapes.TrailingInput
