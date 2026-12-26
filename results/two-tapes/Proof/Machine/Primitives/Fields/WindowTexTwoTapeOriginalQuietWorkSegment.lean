module
public import WindowTexTwoTapeOriginalTrailingWorkRow
public import WindowTexUnitOriginalPortTwoPaidTicks
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Observable work reports for a measured no-consult/no-reply bank
segment. They include the actual pre-tick physical heads. -/
def texTwoTapeOriginalQuietReports {q a b : Nat} {Cmd Reply : Type}
    (R : Nat → Configuration q a b) (cursor ordinal : Nat) :
    Nat → Nat → List (TrailingReport 2 Cmd Reply)
  | _,0 => []
  | start,n+1 =>
    ⟨cursor,texTwoTapeOriginalHeads (R start),ordinal,none,none,none⟩ ::
      texTwoTapeOriginalQuietReports R cursor ordinal (start+1) n

/-- Same fixed original pre-driver across a measured physical bank
segment. The hypotheses are its literal mounted work rows, not an
assumption of a reached trailing end-state or an external outcome. -/
theorem texTwoTapeOriginalQuietWorkSegment {q a b k : Nat} {Q Γ : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q (TexTwoTapeOriginalWord a b) Γ)
    (T : Table q a b) (c : Configuration q a b) (ctrl : Nat → Q)
    (source : TwoTapes.StagedDecoder.CommandSchedule (OriginalPaperParallelAction k Γ))
    (coins : TwoTapes.StagedDecoder.CoinTable)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k Γ)))
    (start paid : Nat)
    (rows : ∀ t, start≤t → t<start+paid →
      let x := run T c t
      P.asks (ctrl t) (texTwoTapeOriginalScan x)=false ∧
      P.workTick (ctrl t) (texTwoTapeOriginalScan x) none=
        texTwoTapeOriginalRow (T x.state (x.tapeA x.headA) (x.tapeB x.headB))
          (fun _ => ctrl (t+1)) none) :
    let D := originalPaperPreDriver P
    let R := run T c
    let W := fun t => (⟨texTwoTapeOriginalConfig (R t) (.working (ctrl t)) ordinal coin,cursor,latch⟩ :
      TrailingState 2 (OriginalPaperPreDriverPhase Q) (TexTwoTapeOriginalWord a b)
        (OriginalPaperParallelAction k Γ))
    texUnitOriginalRunWork D source coins paid (W start)=
      some (W (start+paid),texTwoTapeOriginalQuietReports R cursor ordinal start paid) := by
  intro D R W
  induction paid generalizing start with
  | zero => rfl
  | succ paid ih =>
    let x := R start
    have row := rows start (Nat.le_refl _) (by omega)
    obtain ⟨ask,act⟩ := row
    have step1 : trailingStep D source coins (W start)=
        some (W (start+1),⟨cursor,texTwoTapeOriginalHeads x,ordinal,none,none,none⟩) :=
      texTwoTapeOriginalTrailingWorkRow P T x (ctrl start) (fun _ => ctrl (start+1))
        none source coins ordinal coin cursor latch ask act
    have tail := ih (start+1) (fun t lower upper =>
      rows t (by omega) (by omega))
    rw [texUnitOriginalRunWork,step1]
    simp only [Option.bind_eq_bind, Option.bind]
    rw [tail,texTwoTapeOriginalQuietReports]
    have clock : start+1+paid=start+(paid+1) := by omega
    rw [clock]
    rfl

end TwoTapes.Physical.Preparation
