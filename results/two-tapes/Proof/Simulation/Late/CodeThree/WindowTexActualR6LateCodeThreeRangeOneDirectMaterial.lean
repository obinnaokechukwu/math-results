module
public import WindowTexActualLateCodeThreeBanksMaterial
public import WindowTexActualR6LateBranchDirectMaterial
public import WindowTexActualR6LateRangeThreeDirectMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal original fixed range1 layout before the existing branch19:
reset15, choice3, positive17, zero15, all-lane writer11k+1.
All producing retags are fixed by selected physical bank widths. -/
theorem texActualR6LateCodeThreePrepareRoomMaterial (W:TexActualR6CoreWidthsMaterial) :
    0+15≤texActualR6CoreRangeWidthMaterial W 1 := by change 15≤70+11*W.lanes; omega
theorem texActualR6LateCodeThreeChooseRoomMaterial (W:TexActualR6CoreWidthsMaterial) :
    15+3≤texActualR6CoreRangeWidthMaterial W 1 := by change 18≤70+11*W.lanes; omega
theorem texActualR6LateCodeThreePositiveRoomMaterial (W:TexActualR6CoreWidthsMaterial) :
    18+17≤texActualR6CoreRangeWidthMaterial W 1 := by change 35≤70+11*W.lanes; omega
theorem texActualR6LateCodeThreeZeroRoomMaterial (W:TexActualR6CoreWidthsMaterial) :
    35+15≤texActualR6CoreRangeWidthMaterial W 1 := by change 50≤70+11*W.lanes; omega
theorem texActualR6LateCodeThreeWriterRoomMaterial (W:TexActualR6CoreWidthsMaterial) :
    50+(11*W.lanes+1)≤texActualR6CoreRangeWidthMaterial W 1 := by change 50+(11*W.lanes+1)≤70+11*W.lanes; omega

def texActualR6LateCodeThreePrepareExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) (i:Fin 15) :
    Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=14 then some (texActualR6MovingRangeSubModeMaterial q W 1 15 (texActualR6LateCodeThreeChooseRoomMaterial W) (0:Fin 3)) else none

def texActualR6LateCodeThreeChooseExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) (i:Fin 3) :
    Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=1 then some (texActualR6MovingRangeSubModeMaterial q W 1 35 (texActualR6LateCodeThreeZeroRoomMaterial W) (0:Fin 15))
  else if i=2 then some (texActualR6MovingRangeSubModeMaterial q W 1 18 (texActualR6LateCodeThreePositiveRoomMaterial W) (0:Fin 17))
  else none

def texActualR6LateCodeThreeWriterStartMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6MovingRangeSubModeMaterial q W 1 50 (texActualR6LateCodeThreeWriterRoomMaterial W)
    (texOriginalFailedDirectLaneImage (⟨0,hk⟩:Fin W.lanes) (5:Fin 11))

def texActualR6LateCodeThreePositiveExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes) (i:Fin 17) :
    Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=16 then some (texActualR6LateCodeThreeWriterStartMaterial q W hk) else none

def texActualR6LateCodeThreeZeroExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes) (i:Fin 15) :
    Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=14 then some (texActualR6LateCodeThreeWriterStartMaterial q W hk) else none

def texActualR6LateCodeThreeWriterExitMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) (i:Fin (11*W.lanes+1)) :
    Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=Fin.last (11*W.lanes) then some (texActualR6FailedSuffixLateBranchModeMaterial q W) else none

def texActualR6LateCodeThreeRangeOneDirectMaterial {q a b:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :=
  let writer:=texActualR6MovingRangeSubSuffixMaterial W 1 50 (texActualR6LateCodeThreeWriterRoomMaterial W)
    C.writer (texActualR6LateCodeThreeWriterExitMaterial q W) rest
  let zero:=texActualR6MovingRangeSubSuffixMaterial W 1 35 (texActualR6LateCodeThreeZeroRoomMaterial W)
    C.zero (texActualR6LateCodeThreeZeroExitMaterial q W hk) writer
  let positive:=texActualR6MovingRangeSubSuffixMaterial W 1 18 (texActualR6LateCodeThreePositiveRoomMaterial W)
    C.positive (texActualR6LateCodeThreePositiveExitMaterial q W hk) zero
  let choose:=texActualR6MovingRangeSubSuffixMaterial W 1 15 (texActualR6LateCodeThreeChooseRoomMaterial W)
    C.choose (texActualR6LateCodeThreeChooseExitMaterial q W) positive
  texActualR6MovingRangeSubSuffixMaterial W 1 0 (texActualR6LateCodeThreePrepareRoomMaterial W)
    C.prepared (texActualR6LateCodeThreePrepareExitMaterial q W) choose

theorem texActualR6LateCodeThreeInitialSeamMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) :
    texActualR6MovingRangeSubModeMaterial q W 1 0 (texActualR6LateCodeThreePrepareRoomMaterial W) (0:Fin 15)=
      texActualR6LateReturnResetModeMaterial q W := by
  apply Fin.ext
  rfl

end TwoTapes.Physical.Preparation
