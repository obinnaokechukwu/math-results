module
public import WindowTexActualRunWorkPrefixJoinMaterial
public import WindowTexTwoTapeOriginalQuietWorkSegment
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Adjacent clocks of the same fixed physical table, with no
intermediate configuration chosen independently of the actual run. -/
theorem texActualPhysicalRunAddMaterial {q a b : Nat}
    (S : Table q a b) (c : Configuration q a b) (m n : Nat) :
    run S c (m+n)=run S (run S c m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step S (run S c (m+n))=step S (run S (run S c m) n)
    rw [ih]

/-- The report list contains the real heads at every paid clock.
Concatenation neither deletes the join tick nor inserts a fake one. -/
theorem texActualQuietReportListAppendMaterial {q a b : Nat} {Cmd Reply : Type}
    (R : Nat→Configuration q a b) (cursor ordinal start m n : Nat) :
    texTwoTapeOriginalQuietReports (Cmd:=Cmd) (Reply:=Reply) R cursor ordinal start (m+n)=
      texTwoTapeOriginalQuietReports R cursor ordinal start m ++
      texTwoTapeOriginalQuietReports R cursor ordinal (start+m) n := by
  induction m generalizing start with
  | zero =>
    simp only [Nat.zero_add,Nat.add_zero,texTwoTapeOriginalQuietReports,List.nil_append]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega]
    have eq := ih (start+1)
    have idx : start+1+m=start+(m+1) := by omega
    rw [idx] at eq
    simp only [texTwoTapeOriginalQuietReports,List.cons_append,eq]

/-- Reports of an actual continuation are precisely the shifted
reports of the original physical run, with the same fixed cursor and
ordinal. The physical seam itself is determined by that original run. -/
theorem texActualQuietReportListShiftMaterial {q a b : Nat} {Cmd Reply : Type}
    (S : Table q a b) (c : Configuration q a b) (m cursor ordinal start n : Nat) :
    texTwoTapeOriginalQuietReports (Cmd:=Cmd) (Reply:=Reply) (run S (run S c m)) cursor ordinal start n=
      texTwoTapeOriginalQuietReports (run S c) cursor ordinal (m+start) n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have h := (texActualPhysicalRunAddMaterial S c m start).symm
    have eq := ih (start+1)
    rw [show m+(start+1)=m+start+1 by omega] at eq
    simp only [texTwoTapeOriginalQuietReports,h,eq]

/-- Two actual, adjacent no-consult/no-reply measured segments of the
same fixed program produce the exact actual paid Work at every clock
of their concatenation. The second segment starts from the literal
first physical endpoint and the same virtual state, cursor, ordinal,
and latch represented by wrap. No future segment or report is assumed
past its already supplied actual Work prefix. -/
theorem texActualQuietPhysicalWorkConcatEveryPrefixMaterial
    {q a b : Nat} {Q Cmd Sym Reply : Type}
    (S : Table q a b) (c : Configuration q a b)
    (M : TrailingMachine 2 Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (wrap : Configuration q a b→TrailingState 2 Q Sym Cmd)
    (cursor ordinal m n : Nat)
    (left : ∀ t≤m,texUnitOriginalRunWork M source coins t (wrap c)=
      some (wrap (run S c t),texTwoTapeOriginalQuietReports (run S c) cursor ordinal 0 t))
    (right : ∀ t≤n,texUnitOriginalRunWork M source coins t (wrap (run S c m))=
      some (wrap (run S (run S c m) t),texTwoTapeOriginalQuietReports (run S (run S c m)) cursor ordinal 0 t)) :
    ∀ t≤m+n,texUnitOriginalRunWork M source coins t (wrap c)=
      some (wrap (run S c t),texTwoTapeOriginalQuietReports (run S c) cursor ordinal 0 t) := by
  intro t ht
  by_cases inside : t≤m
  · exact left t inside
  · let d:=t-m
    have dFit : d≤n := by dsimp [d]; omega
    have date : m+d=t := by dsimp [d]; omega
    have actual:=texUnitOriginalRunWorkJoin M source coins m d (wrap c)
      (wrap (run S c m)) (wrap (run S (run S c m) d))
      (texTwoTapeOriginalQuietReports (run S c) cursor ordinal 0 m)
      (texTwoTapeOriginalQuietReports (run S (run S c m)) cursor ordinal 0 d)
      (left m (Nat.le_refl _)) (right d dFit)
    have app : texTwoTapeOriginalQuietReports (Cmd:=Cmd) (Reply:=Reply) (run S c) cursor ordinal 0 (m+d)=
        texTwoTapeOriginalQuietReports (run S c) cursor ordinal 0 m ++
        texTwoTapeOriginalQuietReports (run S c) cursor ordinal m d := by
      simpa only [Nat.zero_add] using
        texActualQuietReportListAppendMaterial (Cmd:=Cmd) (Reply:=Reply) (run S c) cursor ordinal 0 m d
    rw [←texActualPhysicalRunAddMaterial S c m d,
      texActualQuietReportListShiftMaterial S c m cursor ordinal 0 d,Nat.add_zero,←app,date] at actual
    exact actual

end TwoTapes.Physical.Preparation
