module
public import WindowTexActualR6MovingRangeSubMaterial
public import WindowTexOriginalActualMovingFullReturnTable
public import WindowTexOriginalActualMovingLastDecisionTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texActualR6MovingReturnDecisionModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {K k : Nat} (width : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20) (i : Fin 20) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6MovingRangeSubModeMaterial q W 10 (texOriginalActualMovingFullReturnCount K k)
    (by change texOriginalActualMovingFullReturnCount K k+20≤W.movingCopy; rw [width]) i

def texActualR6MovingReturnExitMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {K k : Nat} (width : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20)
    (i : Fin (texOriginalActualMovingFullReturnCount K k)) : Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=texOriginalActualMovingFullReturnPositiveStop K k ∨ i=texOriginalActualMovingFullReturnNegativeStop K k then
    some (texActualR6MovingReturnDecisionModeMaterial q W width 0)
  else none

def texActualR6MovingReturnDecisionExitMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1)) (i : Fin 20) :
    Option (Fin (q+texActualR6CoreExtraMaterial W)) :=
  if i=texOriginalActualMovingOrdinaryStop then
    some (texActualR6MovingFitModeMaterial q W fitWidth ⟨0,by unfold texActualDetectorAllFitCount; omega⟩)
  else if i=texOriginalActualMovingLastStop then some (texActualR6MovingLastEntryMaterial q W postWidth)
  else none

/-- Literal original two subranges of actual range10. Both
true full-return terminals retag to the ordinary measured
decision bank, its 15/19 terminal rows alone retag to
range11 fit or the already-native actual range13 last flag. -/
def texActualR6MovingReturnSuffixMaterial {q a b K k : Nat} (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (body : Table (texOriginalActualMovingFullReturnCount K k) a b) (decision : Table 20 a b)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b) :=
  let count:=texOriginalActualMovingFullReturnCount K k
  let bodyRoom:0+count≤texActualR6CoreRangeWidthMaterial W 10 := by change 0+count≤W.movingCopy; rw [width]; dsimp [count]; omega
  let decRoom:count+20≤texActualR6CoreRangeWidthMaterial W 10 := by change count+20≤W.movingCopy; rw [width]
  let later:=texActualR6MovingRangeSubSuffixMaterial W 10 count decRoom decision
    (texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth) rest
  texActualR6MovingRangeSubSuffixMaterial W 10 0 bodyRoom body
    (texActualR6MovingReturnExitMaterial q W width) later

theorem texActualR6MovingReturnLiteralTerminalRoutesMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {K k : Nat} (width : W.movingCopy=texOriginalActualMovingFullReturnCount K k+20)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1)) :
    texActualR6MovingReturnExitMaterial q W width (texOriginalActualMovingFullReturnPositiveStop K k)=
      some (texActualR6MovingReturnDecisionModeMaterial q W width 0) ∧
    texActualR6MovingReturnExitMaterial q W width (texOriginalActualMovingFullReturnNegativeStop K k)=
      some (texActualR6MovingReturnDecisionModeMaterial q W width 0) ∧
    texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth texOriginalActualMovingOrdinaryStop=
      some (texActualR6MovingFitModeMaterial q W fitWidth ⟨0,by unfold texActualDetectorAllFitCount; omega⟩) ∧
    texActualR6MovingReturnDecisionExitMaterial q W fitWidth postWidth texOriginalActualMovingLastStop=
      some (texActualR6MovingLastEntryMaterial q W postWidth) := by
  unfold texActualR6MovingReturnExitMaterial texActualR6MovingReturnDecisionExitMaterial
  refine ⟨ite_eq_left (Or.inl rfl),ite_eq_left (Or.inr rfl),ite_eq_left rfl,?_⟩
  rw [ite_eq_right (by decide : texOriginalActualMovingLastStop≠texOriginalActualMovingOrdinaryStop),ite_eq_left rfl]

end TwoTapes.Physical.Preparation
