module
public import WindowTexActualDetectorSelectedShortObserverFactors
public import WindowTexActualSelectedBroadcast10AtReachedMaterial
public import WindowTexActualSelectedFirstCleanupRewindMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual first short A ruler survives the selected order and mirror,
raw-preserving reflection, later-slot-only broadcast and exact cleanup
rewind. In particular this does not use a broadcast write when N=0. -/
theorem texActualFirstSignShortChartCustodyMaterial {a p : Nat}
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (A1 : Int) (K m N : Nat) (Kroom : 8≤K)
    (cue order mirror reflected broadcast ready : Int→Fin (TexActualSuccessShiftA p a))
    (shortChart : ∀ i<m,let w:=cue (A1+Int.ofNat i)
      rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0) ∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    (orderHeld : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (order z)=
      texEpochIncomingSlotProtected hp (cue z))
    (mirrorEcho : mirror=order)
    (reflectRaw : ∀ z,stationarySlotOld (by decide : 0<2) (reflected z)=
      stationarySlotOld (by decide : 0<2) (mirror z))
    (broadcastExterior : ∀ z,(∀ j<N,∀ i<m,z≠A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)) →
      broadcast z=reflected z)
    (cleanupEcho : ready=broadcast) :
    ∀ i<m,let w:=ready (A1+Int.ofNat i)
      rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0) ∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m) := by
  intro i hi
  let z:=A1+Int.ofNat i
  have width : m≤K*m := by
    have h:=Nat.mul_le_mul_right m (show 1≤K by omega)
    simpa only [Nat.one_mul] using h
  have off (j : Nat) (_hj : j<N) (t : Nat) (_ht : t<m) :
      z≠A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+t) := by
    have iSmall : i<K*m := hi.trans_le width
    have left : z<A1+Int.ofNat (K*m) :=
      Int.add_lt_add_left (Int.ofNat_lt.mpr iSmall) A1
    have right : A1+Int.ofNat (K*m)≤A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+t) :=
      Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    exact ne_of_lt (left.trans_le right)
  have held : texActualDetectorFixedShortRead hp ha hA (ready z)=
      texActualDetectorFixedShortRead hp ha hA (cue z) := by
    rw [cleanupEcho,broadcastExterior z off]
    calc
      _ = texActualDetectorFixedShortRead hp ha hA (mirror z) := by
        unfold texActualDetectorFixedShortRead
        rw [reflectRaw z]
      _ = texActualDetectorFixedShortRead hp ha hA (cue z) := by
        rw [mirrorEcho]
        exact texActualDetectorFixedShortReadFactors hp ha hA (order z) (cue z) (orderHeld z)
  change rulerLowBit (texActualDetectorFixedShortRead hp ha hA (ready z))=_ ∧
    rulerHighBit (texActualDetectorFixedShortRead hp ha hA (ready z))=_
  rw [held]
  exact shortChart i hi

end TwoTapes.Physical.Preparation
