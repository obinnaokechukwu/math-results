module
public import WindowTexActualR6MovingReturnSuffixRowsMaterial
public import WindowTexActualR6EpochSentinelMovingReturnQuietWorkMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingReturnDecisionRetagBranchMaterial {q K k opening closing:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (returnWidth:W.movingCopy=texOriginalActualMovingFullReturnCount K k+20)
    (fitWidth:texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (postWidth:W.movingWrite=112+(k+116)*(k-1+1)) (i:Fin 20)
    (hit:i=texOriginalActualMovingOrdinaryStop∨i=texOriginalActualMovingLastStop):
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let room:=texActualR6MovingReturnDecisionRoomMaterial W returnWidth
    let out:=fun j=>lift (texActualR6MovingRangeSubRetagMaterial q W 10 (texOriginalActualMovingFullReturnCount K k) room
      (texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth) j)
    out i=(if i=texOriginalActualMovingOrdinaryStop then
      lift (texActualR6MovingFitModeMaterial q W fitWidth ⟨0,by unfold texActualDetectorAllFitCount; omega⟩)
      else lift (texActualR6MovingLastEntryMaterial q W postWidth)) :=by
  intro lift room out
  rcases hit with ordinary|last
  · simp [out,texActualR6MovingRangeSubRetagMaterial,texActualR6MovingReturnDecisionExitMaterial,ordinary]
  · have ne:texOriginalActualMovingLastStop≠texOriginalActualMovingOrdinaryStop:=by decide
    simp [out,texActualR6MovingRangeSubRetagMaterial,texActualR6MovingReturnDecisionExitMaterial,ne,last]

end TwoTapes.Physical.Preparation
