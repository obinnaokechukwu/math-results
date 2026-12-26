module
public import WindowTexActualStartupMirrorCleanStampRowsMaterial
public import WindowTexActualSelectedOuterStartupRun
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal candidate pre-deposit mode classifier for the selected
full startup with its real 9 inserted width-bank states. The deposit
is at base/base+1, rewind at base+2/base+3, and the width-only modes
are base+4,...,base+12 before the original continuation. The later
arithmetic/allocator append starts at base+13. The actual chronology
still has to be proved; no runtime selector is supplied. -/
def texActualSelectedMirrorPreClearModeMaterial (k : Nat) {n : Nat}
    (mode : Fin n) : Bool :=
  let base:=texActualSelectedMirrorDepositBase k
  decide (mode.val<base ∨ (base+4≤mode.val ∧ mode.val<base+13))

theorem texActualSelectedMirrorPreClearModeOnPreMaterial (k : Nat) {n : Nat}
    (mode : Fin n) :
    let base:=texActualSelectedMirrorDepositBase k
    mode.val<base ∨ (base+4≤mode.val ∧ mode.val<base+13) →
    texActualSelectedMirrorPreClearModeMaterial k mode=true := by
  intro base pre
  exact decide_eq_true pre

theorem texActualSelectedMirrorPreClearModeOffPostMaterial (k : Nat) {n : Nat}
    (mode : Fin n) :
    let base:=texActualSelectedMirrorDepositBase k
    (base+2≤mode.val ∧ mode.val<base+4) ∨ base+13≤mode.val →
    texActualSelectedMirrorPreClearModeMaterial k mode=false := by
  intro base post
  apply decide_eq_false
  intro pre
  change mode.val<base ∨ (base+4≤mode.val ∧ mode.val<base+13) at pre
  rcases post with rewind|append <;> rcases pre with low|width <;> omega

/-- Distinct clean-stamped R6 startup: identical actual raw and
A endpoint plane, no added states or moves. The finite pre-mode
selector is the literal current width/arithmetic range; the raw
projection alone does not establish its actual chronology or
claim old whole outer B equality. -/
def texActualR6CleanStampedFullStartupMaterial {n a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (raw : Table n a b) :
    Table n (2*a) (TexEpochRecordGuideSize g*b) :=
  texActualStartupMirrorCleanStampTableMaterial D hg (texActualSelectedOuterAOldTable raw)
    (texActualSelectedMirrorDepositBase k) (texActualSelectedMirrorPreClearModeMaterial k)

/-- The old outer echo and new actual clean-stamped full-startup
components have exactly the same raw-B projection, entire A tape,
mode and both head positions at every original paid clock. This
uses the actual clean-stamp row projection theorem, not a claim that the
whole physical tape B or whole fixed P is unchanged. -/
theorem texActualR6CleanStampedFullStartupProjectionMaterial {n a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (raw : Table n a b)
    (seed : Configuration n (2*a) (TexEpochRecordGuideSize g*b)) :
    let old:=run (texActualSelectedOuterStartupTable hg raw) seed
    let stamped:=run (texActualR6CleanStampedFullStartupMaterial D hg raw) seed
    ∀ t,
      texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) (stamped t)=
        texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) (old t) ∧
      (stamped t).state=(old t).state ∧ (stamped t).tapeA=(old t).tapeA ∧
      (stamped t).headA=(old t).headA ∧ (stamped t).headB=(old t).headB ∧
      ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((stamped t).tapeB z)=
        stationarySlotOld (texEpochRecordGuidePos hg) ((old t).tapeB z) := by
  intro old stamped t
  let gr:=texEpochRecordGuidePos hg
  let liftA:=texActualSelectedOuterAOldTable raw
  let oldTable:=texActualSelectedOuterStartupTable hg raw
  have commutes : oldTable=texOriginalFixedGuidePlaneOldTable gr liftA :=rfl
  have markedEq : texOriginalFixedGuidePlaneOldProject gr (stamped t)=
      run liftA (texOriginalFixedGuidePlaneOldProject gr seed) t :=
    texActualStartupMirrorCleanStampProjectedRunMaterial D hg liftA (texActualSelectedMirrorDepositBase k)
      (texActualSelectedMirrorPreClearModeMaterial k) seed t
  have oldEq : texOriginalFixedGuidePlaneOldProject gr (old t)=
      run liftA (texOriginalFixedGuidePlaneOldProject gr seed) t := by
    change texOriginalFixedGuidePlaneOldProject gr (run oldTable seed t)=_
    rw [commutes]
    exact (texOriginalFixedGuidePlaneOldRun gr liftA seed t).1
  have both:=markedEq.trans oldEq.symm
  exact ⟨both,
    congrArg (fun c : Configuration n (2*a) b=>c.state) both,
    congrArg (fun c : Configuration n (2*a) b=>c.tapeA) both,
    congrArg (fun c : Configuration n (2*a) b=>c.headA) both,
    congrArg (fun c : Configuration n (2*a) b=>c.headB) both,
    fun z=>congrArg (fun c=>c.tapeB z) both⟩

/-- The actual first allocator stop and its strict earlier-prefix
exclusion transport from the genuine measured old component
to the actual newly clean-stamped component, with exactly the same
paid cut. The stamped table is the one to be mounted, never
an assumed whole-program equivalence. -/
theorem texActualR6CleanStampedFullStartupFirstStopMaterial {n a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (raw : Table n a b)
    (seed : Configuration n (2*a) (TexEpochRecordGuideSize g*b))
    (stop : Fin n) (cut : Nat) :
    let old:=run (texActualSelectedOuterStartupTable hg raw) seed
    let stamped:=run (texActualR6CleanStampedFullStartupMaterial D hg raw) seed
    (∀ t<cut,(old t).state≠stop) → (old cut).state=stop →
    (∀ t<cut,(stamped t).state≠stop) ∧ (stamped cut).state=stop := by
  intro old stamped early hit
  have states (t : Nat) : (stamped t).state=(old t).state :=
    (texActualR6CleanStampedFullStartupProjectionMaterial D hg raw seed t).2.1
  refine ⟨?_,(states cut).trans hit⟩
  intro t ht
  rw [states]
  exact early t ht

end TwoTapes.Physical.Preparation
