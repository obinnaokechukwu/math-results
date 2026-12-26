module
public import WindowTexActualR6CoreDispatchedRowsMaterial
public import WindowTexActualR6StartupSentinelAddressesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The concrete R6 root-unit return premises follow from its
literal existing finite ranges and actual dispatched row, not
from hypothetical physical behavior. This is the exact static
bridge needed by the selected cold epoch and positive root
caller, including producer/live separation. -/
theorem texActualR6RootUnitReturnStaticRowsMaterial {q a p b r : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q a (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes a (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 a (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) a (r*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin (r*TexActualR6DecoderRawBMaterial p b) →
      Instruction (q+texActualR6CoreExtraMaterial W) a (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy) :
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let returned:=texActualR6ReturnedModeMaterial q W
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let producer:=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop)
    let live:=texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelHomeLocalMaterial W 0)
    peek≠producer ∧ peek≠live ∧ zero≠returned ∧ returned≠peek ∧ peek≠zero ∧ returned≠producer ∧ returned≠live ∧
    ∀ x y,core returned x y=⟨peek,x,y,.stay,.left⟩ :=by
  intro core returned peek zero producer live
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact texActualR6CoreModesDisjointMaterial q W 20 0 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop)
  · exact texActualR6CoreModesDisjointMaterial q W 20 0 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ (texActualR6StartupSentinelHomeLocalMaterial W 0)
  · exact texActualR6CoreModesDisjointMaterial q W 22 19 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩
  · exact texActualR6CoreModesDisjointMaterial q W 19 20 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩
  · exact texActualR6CoreModesDisjointMaterial q W 20 22 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩
  · exact texActualR6CoreModesDisjointMaterial q W 19 0 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop)
  · exact texActualR6CoreModesDisjointMaterial q W 19 0 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ (texActualR6StartupSentinelHomeLocalMaterial W 0)
  · intro x y
    exact (texActualR6CoreActualNonrootRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry x y).1

end TwoTapes.Physical.Preparation
