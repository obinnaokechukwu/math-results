module
public import WindowGeneralTaggedSeek
public import WindowUnaryStationarySlotPayloadCodec
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- New literal specialization of the already tracked general
read-only tagged seek to A with B parked. Its exact witness is
runTaggedSeek; this is not the missing historical parked-A module. -/
def texActualParkedASeekMaterial {a b : Nat} (home : Fin a→Bool)
    (dir : CopyDirection) : Table 2 a b :=
  taggedSeekTable .a dir home (fun _=>false)

/-- Three finite controls refine the original two-state reverse A seek.
0 has not encountered the first allocated low, 1 has encountered it,
2 is the original terminal. The physical B word and original inner A
row/motions are exactly the old seek, not a new algorithm. -/
def texRefinedSentinelAHomeMode (q : Fin 3) : Fin 2 :=
  if q=2 then 1 else 0

def texRefinedSentinelAHomeTable {a b : Nat}
    (home low : Fin a→Bool) : Table 3 (2*a) b :=
  fun q x y=>
    let raw := stationarySlotOld (by decide : 0<2) x
    let row := texActualParkedASeekMaterial (b:=b) home .reverse (texRefinedSentinelAHomeMode q) raw y
    let found := decide (q=0) && low raw
    let next : Fin 3 := if row.state=1 then 2 else if q=1 ∨ found=true then 1 else 0
    let flag : Fin 2 := if q=2 then stationarySlotPayload (by decide : 0<2) x else if found then 1 else 0
    ⟨next,stationarySlotWord flag row.writeA,row.writeB,row.moveA,row.moveB⟩

theorem texRefinedSentinelAHomeRowProjection {a b : Nat}
    (home low : Fin a→Bool) (q : Fin 3) (x : Fin (2*a)) (y : Fin b) :
    let old:=texActualParkedASeekMaterial (b:=b) home .reverse (texRefinedSentinelAHomeMode q)
      (stationarySlotOld (by decide : 0<2) x) y
    let w:=texRefinedSentinelAHomeTable home low q x y
    texRefinedSentinelAHomeMode w.state=old.state ∧
    stationarySlotOld (by decide : 0<2) w.writeA=old.writeA ∧
    w.writeB=old.writeB ∧ w.moveA=old.moveA ∧ w.moveB=old.moveB := by
  intro old w
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · have nonone (h : old.state≠1) : old.state=0 := by
      apply Fin.ext
      have cap:=old.state.isLt
      have ne:old.state.val≠1:=fun h' =>h (Fin.ext h')
      omega
    unfold w texRefinedSentinelAHomeTable
    change texRefinedSentinelAHomeMode (if old.state=1 then 2 else if q=1 ∨
      (decide (q=0) && low (stationarySlotOld (by decide : 0<2) x))=true then 1 else 0)=old.state
    by_cases h : old.state=1
    · rw [ite_eq_left h,h]
      rfl
    · rw [ite_eq_right h,nonone h]
      split <;> rfl
  · unfold w texRefinedSentinelAHomeTable
    exact stationarySlotOld_word (by decide : 0<2) _ _

def texRefinedSentinelAHomeProject {a b : Nat} (c : Configuration 3 (2*a) b) : Configuration 2 a b :=
  ⟨texRefinedSentinelAHomeMode c.state,fun z=>stationarySlotOld (by decide : 0<2) (c.tapeA z),
    c.tapeB,c.headA,c.headB⟩

theorem texRefinedSentinelAHomeStepProjects {a b : Nat} (home low : Fin a→Bool)
    (c : Configuration 3 (2*a) b) :
    texRefinedSentinelAHomeProject (step (texRefinedSentinelAHomeTable home low) c)=
      step (texActualParkedASeekMaterial (b:=b) home .reverse) (texRefinedSentinelAHomeProject c) := by
  let w:=texRefinedSentinelAHomeTable home low c.state (c.tapeA c.headA) (c.tapeB c.headB)
  let old:=texActualParkedASeekMaterial (b:=b) home .reverse (texRefinedSentinelAHomeMode c.state)
    (stationarySlotOld (by decide : 0<2) (c.tapeA c.headA)) (c.tapeB c.headB)
  obtain ⟨state,rawA,wordB,moveA,moveB⟩:=texRefinedSentinelAHomeRowProjection home low c.state
    (c.tapeA c.headA) (c.tapeB c.headB)
  have cells : (fun z=>stationarySlotOld (by decide : 0<2) (overwrite c.tapeA c.headA w.writeA z))=
      overwrite (fun z=>stationarySlotOld (by decide : 0<2) (c.tapeA z)) c.headA old.writeA := by
    funext z
    by_cases eq:z=c.headA
    · rw [eq,overwrite,ite_eq_left rfl,overwrite,ite_eq_left rfl]
      exact rawA
    · rw [overwrite,ite_eq_right eq,overwrite,ite_eq_right eq]
  change (⟨texRefinedSentinelAHomeMode w.state,
      fun z=>stationarySlotOld (by decide : 0<2) (overwrite c.tapeA c.headA w.writeA z),
      overwrite c.tapeB c.headB w.writeB,c.headA+w.moveA.delta,c.headB+w.moveB.delta⟩:Configuration 2 a b)=
    ⟨old.state,overwrite (fun z=>stationarySlotOld (by decide : 0<2) (c.tapeA z)) c.headA old.writeA,
      overwrite c.tapeB c.headB old.writeB,c.headA+old.moveA.delta,c.headB+old.moveB.delta⟩
  rw [show texRefinedSentinelAHomeMode w.state=old.state from state,cells,
    show w.writeB=old.writeB from wordB,show w.moveA=old.moveA from moveA,show w.moveB=old.moveB from moveB]

theorem texRefinedSentinelAHomeRunProjects {a b : Nat} (home low : Fin a→Bool)
    (c : Configuration 3 (2*a) b) (t : Nat) :
    texRefinedSentinelAHomeProject (run (texRefinedSentinelAHomeTable home low) c t)=
      run (texActualParkedASeekMaterial (b:=b) home .reverse) (texRefinedSentinelAHomeProject c) t := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    exact (texRefinedSentinelAHomeStepProjects home low
      (run (texRefinedSentinelAHomeTable home low) c t)).trans
      (congrArg (step (texActualParkedASeekMaterial (b:=b) home .reverse)) ih)

end TwoTapes.Physical.Preparation
