module
public import WindowTexActualR6MovingPostSubrangeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original literal physical post bank widths. Each field will be
instantiated with its measured raw physical owner; this finite
structure alone does not assert actual execution or correctness. -/
structure TexActualR6MovingPostBanksMaterial (k a b : Nat) where
  success : Table 49 a b
  failedFlag : Table 6 a b
  lastFlag : Table 2 a b
  countdown : Table 17 a b
  wall : Table 10 a b
  writeback : Table ((k+116)*(k-1+1)) a b
  decision : Table 20 a b
  failedReanchor : Table 6 a b
  lastHome : Table 2 a b

/-- Exact physical subrange count of the original moving post body. -/
def texActualR6MovingPostWritebackCountMaterial (k : Nat) : Nat := (k+116)*(k-1+1)

/-- The three genuine entrances (success0, failed49, last55)
retain the historical finite routes. The countdown's terminal
is specifically 15 in its 17-state bank. The writeback has
two true terminal lanes at its final two finite modes; no
new stationary row is inserted. The last decision uses
ordinary15 and last19, preserving each producing physical row. -/
def texActualR6MovingPostSuffixMaterial {q a b k : Nat} (W : TexActualR6CoreWidthsMaterial)
    (postWidth : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b)
    (fallback : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :
    Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b :=
  let wb:=texActualR6MovingPostWritebackCountMaterial k
  have size : W.movingWrite=112+wb := postWidth
  let mode (off : Nat) (room : off<W.movingWrite):=texActualR6CoreModeMaterial q W 13 ⟨off,room⟩
  let last:=texActualR6MovingPostSubSuffixMaterial W (110+wb) (by omega) C.lastHome
    (fun i=>if i=1 then some (texActualR6ReturnedModeMaterial q W) else none) fallback
  let reanchor:=texActualR6MovingPostSubSuffixMaterial W (104+wb) (by omega) C.failedReanchor
    (fun i=>if i=5 then some (texActualR6MovingFailedClearModeMaterial q W) else none) last
  let decideBank:=texActualR6MovingPostSubSuffixMaterial W (84+wb) (by omega) C.decision
    (fun i=>if i=15 then some (mode (104+wb) (by omega))
      else if i=19 then some (mode (110+wb) (by omega)) else none) reanchor
  let writeback:=texActualR6MovingPostSubSuffixMaterial W 84 (by change 84+wb≤W.movingWrite; omega) C.writeback
    (fun i=>if i.val+2=wb ∨ i.val+1=wb then some (mode (84+wb) (by omega)) else none) decideBank
  let wall:=texActualR6MovingPostSubSuffixMaterial W 74 (by omega) C.wall
    (fun i=>if i=9 then some (mode 84 (by omega)) else none) writeback
  let countdown:=texActualR6MovingPostSubSuffixMaterial W 57 (by omega) C.countdown
    (fun i=>if i=15 then some (mode 74 (by omega)) else none) wall
  let lastFlag:=texActualR6MovingPostSubSuffixMaterial W 55 (by omega) C.lastFlag
    (fun i=>if i=1 then some (mode 57 (by omega)) else none) countdown
  let failedFlag:=texActualR6MovingPostSubSuffixMaterial W 49 (by omega) C.failedFlag
    (fun i=>if i=5 then some (mode 57 (by omega)) else none) lastFlag
  texActualR6MovingPostSubSuffixMaterial W 0 (by omega) C.success
    (fun i=>if i=48 then some (texActualR6MovingCurrentDecisionModeMaterial q W) else none) failedFlag

/-- The writeback final two terminal tests are the exact historical
two padded-mode indices, not a guessed assumption about a run. -/
theorem texActualR6MovingPostWritebackExitValuesMaterial (k : Nat) :
    let w:=k+116
    let wb:=texActualR6MovingPostWritebackCountMaterial k
    (w*(k-1)+(w-2))+2=wb ∧ (w*(k-1)+(w-1))+1=wb := by
  intro w wb
  have width : 2≤w := by dsimp [w]; omega
  have size : wb=w*(k-1)+w := by
    unfold wb texActualR6MovingPostWritebackCountMaterial
    change w*(k-1+1)=_
    rw [Nat.mul_add,Nat.mul_one]
  omega

end TwoTapes.Physical.Preparation
