module
public import WindowTexActualFirstReturnedLaneCoordinatesMaterial
public import WindowTexActualInitialLaneInvariantMaterial
public import WindowTexActualSignedFitExitMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual signed incoming lengths authored by the initial all-lane
physical layout are precisely the first attained child's signed displacement.
This is the same q-coordinate used in the real cue packet, not an
independent velocity witness. -/
theorem texActualInitialMeasuredSignedDisplacementMaterial {k g:Nat}
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (cursor L m:Nat) (fit:m≤L)
    (entry out:TexActualVirtualRecordMaterial k g) (reports:List (Fin k→Fin g))
    (actual:texActualVirtualRun source m cursor entry=some (out,reports)) :
    let qAt:=fun l:Fin k=>(Int.ofNat (2*L)+out.head l-entry.head l).toNat
    let sign:=fun l=>texActualInitialLaneReverseMaterial L (qAt l)
    let used:=fun l=>texActualInitialLaneUsedMaterial L (qAt l)
    (∀ l,used l≤m) ∧
    (∀ l,(if sign l then -Int.ofNat (used l) else Int.ofNat (used l))=out.head l-entry.head l) :=by
  intro qAt sign used
  have coords (l:Fin k):=texActualFirstReturnedLaneCoordinatesMaterial source cursor L m fit entry out reports actual l
  refine ⟨fun l=>(coords l).2.2.2.2.1,?_⟩
  intro l
  have cast:Int.ofNat (qAt l)=Int.ofNat (2*L)+out.head l-entry.head l:=(coords l).1
  by_cases h:qAt l<2*L
  · have sh:sign l=true:=decide_eq_true h
    have uh:used l=2*L-qAt l:=ite_eq_left h
    simp only [sh,ite_true,uh]
    have sub:Int.ofNat (2*L-qAt l)=Int.ofNat (2*L)-Int.ofNat (qAt l):=Int.ofNat_sub (Nat.le_of_lt h)
    rw [sub]
    omega
  · have sh:sign l=false:=decide_eq_false h
    have uh:used l=qAt l-2*L:=ite_eq_right h
    simp only [sh,Bool.false_eq_true,ite_false,uh]
    have sub:Int.ofNat (qAt l-2*L)=Int.ofNat (qAt l)-Int.ofNat (2*L):=Int.ofNat_sub (Nat.le_of_not_gt h)
    rw [sub]
    omega

/-- The physical successful shift advances the actual signed center once.
At moving index j this is exactly the original linear prediction, as
required by the true failed detector node-gap proof. -/
theorem texActualMeasuredMovingPredictionStepMaterial {k:Nat}
    (j:Nat) (moving:1≤j) (start first center:Fin k→Int)
    (sign:Fin k→Bool) (used:Fin k→Nat)
    (signed:∀ l,(if sign l then -Int.ofNat (used l) else Int.ofNat (used l))=first l-start l)
    (prior:∀ l,center l=first l+Int.ofNat (j-1)*(first l-start l)) :
    ∀ l,texActualSignedShiftedCenterMaterial center sign used l=
      first l+Int.ofNat ((j+1)-1)*(first l-start l) :=by
  intro l
  have step:texActualSignedShiftedCenterMaterial center sign used l=
      center l+(if sign l then -Int.ofNat (used l) else Int.ofNat (used l)):=by
    unfold texActualSignedShiftedCenterMaterial
    cases sign l <;> simp [Int.sub_eq_add_neg]
  have cast:Int.ofNat ((j+1)-1)=Int.ofNat (j-1)+1:=by
    change (((j+1)-1:Nat):Int)=((j-1:Nat):Int)+1
    omega
  rw [step,signed l,prior l,cast]
  ring

end TwoTapes.Physical.Preparation
