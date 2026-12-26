module
public import WindowTexActualTotalBinaryStoreLaneTwoRoundsMaterial
public import WindowTexActualVirtualRecordAndRoundMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

def TexActualTotalStoreParallelFrameMaterial {k:Nat}(blank:Fin 3)
    (v:TexActualVirtualRecordMaterial k 3)(logicalStacks:Fin k→List Bool):Prop :=
  ∀ i,TexActualTotalStoreLaneFrameMaterial blank ⟨v.data i,v.head i⟩ (logicalStacks i)

def texActualTotalStoreFirstActionMaterial {k:Nat}
    (blank:Fin 3)(commands:StoreTuple k)(report:Fin k→Fin 3):OriginalPaperParallelAction k (Fin 3) :=
  fun i=>texActualTotalStoreFirstLaneActionMaterial blank (commands i) (report i)

def texActualTotalStoreSecondActionMaterial {k:Nat}
    (blank:Fin 3)(commands:StoreTuple k)(report:Fin k→Fin 3):OriginalPaperParallelAction k (Fin 3) :=
  fun i=>texActualTotalStoreSecondLaneActionMaterial blank (commands i) (report i)

def texActualTotalStoreReplyMaterial {k:Nat}
    (blank:Fin 3)(commands:StoreTuple k)(report:Fin k→Fin 3):Fin k→Bool :=
  fun i=>texActualTotalStoreLaneReplyMaterial blank (commands i) (report i)

def texActualTotalStoreInitialMaterial (k:Nat)(blank:Fin 3):TexActualVirtualRecordMaterial k 3 :=
  ⟨fun _ _=>blank,fun _=>0⟩

theorem texActualTotalStoreInitialFrameMaterial (k:Nat)(blank:Fin 3):
    TexActualTotalStoreParallelFrameMaterial blank (texActualTotalStoreInitialMaterial k blank) (fun _=>[]) := by
  intro i
  exact texActualTotalStoreLaneBlankFrameMaterial blank

/-- Exactly two literal virtual parallel rounds on the actual
pre-report model realize one total binary store product command. No
nonempty invariant, no request from a future command. -/
theorem texActualTotalStoreParallelTwoRoundsMaterial {k:Nat}
    (blank:Fin 3)(v:TexActualVirtualRecordMaterial k 3)(logicalStacks:Fin k→List Bool)(commands:StoreTuple k)
    (frame:TexActualTotalStoreParallelFrameMaterial blank v logicalStacks):
    let pre:=texActualVirtualPreReport v
    let first:=texActualTotalStoreFirstActionMaterial blank commands pre
    let mid:=texActualVirtualRound v first
    let second:=texActualTotalStoreSecondActionMaterial blank commands (texActualVirtualPreReport mid)
    let final:=texActualVirtualRound mid second
    TexActualTotalStoreParallelFrameMaterial blank final (fun i=>originalVirtualStoreStackNext (commands i) (logicalStacks i)) ∧
    texActualTotalStoreReplyMaterial blank commands pre=(fun i=>originalVirtualStoreLogicalReply (commands i) (logicalStacks i)) := by
  intro pre first mid second final
  constructor
  · intro i
    exact (texActualTotalStoreLaneTwoRoundsMaterial blank ⟨v.data i,v.head i⟩ (logicalStacks i) (commands i) (frame i)).1
  · funext i
    exact (texActualTotalStoreLaneTwoRoundsMaterial blank ⟨v.data i,v.head i⟩ (logicalStacks i) (commands i) (frame i)).2

end TwoTapes.Physical.Preparation
