module
public import WindowTexActualLateCodeThreeAObserversMaterial
public import WindowTexActualLateCodeThreeSelectedPrepareMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual old physical A field custody transports the already
painted whole-slot low and both short cues to the genuinely
attained code3 prepared/readback chart. The outer endpoint is a
separate actual authored bit, never inferred from the old word. -/
theorem texActualLateCodeThreePreparedAChartMaterial {p a b Q R:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p)
    (c:Configuration Q (TexActualSuccessShiftA p a) b)
    (y:Configuration R (TexActualSuccessShiftA p a) b) (Aj:Int) (K m:Nat)
    (room:8≤K) (pos:0<m)
    (wholeLo:∀ i<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (c.tapeA (Aj+Int.ofNat i))))=decide (i=0))
    (shortLo:∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA
       (c.tapeA (Aj+Int.ofNat i)))=decide (i=0))
    (shortHi:∀ i<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
       (c.tapeA (Aj+Int.ofNat i)))=decide (i+1=m))
    (kept:∀ z,stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (y.tapeA z))=
      stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (c.tapeA z))) :
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
    let old:=stationaryTaggedSlotOld hp ∘ V
    let low:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let slotLo:=fun w=>rulerLowBit (unitRulerBits (texActualLateCodeThreeOldNavMaterial hN hw ha hA w))
    let slotShortLo:=fun w=>rulerLowBit (texActualLateCodeThreeOldShortMaterial ha hA w)
    let slotShortHi:=fun w=>rulerHighBit (texActualLateCodeThreeOldShortMaterial ha hA w)
    (∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → low (y.tapeA z)=decide (z=Aj)) ∧
    (∀ x w,old x=old w→low x=low w) ∧
    (∀ i<4*m+1,slotLo (old (y.tapeA (Aj+Int.ofNat i)))=decide (i=0)) ∧
    (∀ i<m,slotShortLo (old (y.tapeA (Aj+Int.ofNat i)))=decide (i=0)) ∧
    ∀ i<m,slotShortHi (old (y.tapeA (Aj+Int.ofNat i)))=decide (i+1=m) := by
  intro V old low slotLo slotShortLo slotShortHi
  have lowFactor (x w:Fin (TexActualSuccessShiftA p a)) (eq:old x=old w) : low x=low w := by
    have a:texActualLateCodeThreeOldNavMaterial hN hw ha hA (old x)=
        texActualMovingStageNavReadMaterial hN hw ha hA hp x:=
      (texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp x).1
    have b:texActualLateCodeThreeOldNavMaterial hN hw ha hA (old w)=
        texActualMovingStageNavReadMaterial hN hw ha hA hp w:=
      (texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp w).1
    exact congrArg (fun z=>rulerLowBit (unitRulerBits z))
      (a.symm.trans ((congrArg (texActualLateCodeThreeOldNavMaterial hN hw ha hA) eq).trans b))
  have cap (i:Nat) (hi:i≤4*m) : i<K*m := by
    have h:8*m≤K*m:=Nat.mul_le_mul_right m room
    omega
  refine ⟨?_,lowFactor,?_,?_,?_⟩
  · intro z zl zh
    let i:=(z-Aj).toNat
    have addr:Aj+Int.ofNat i=z := by
      dsimp [i]
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr zl)]
      omega
    have hi:i≤4*m := by
      apply Int.ofNat_le.mp
      have bound:Aj+Int.ofNat i≤Aj+Int.ofNat (4*m) := addr.symm ▸ zh
      exact Int.le_of_add_le_add_left bound
    have oldSame:old (y.tapeA z)=old (c.tapeA z):=kept z
    rw [lowFactor _ _ oldSame,←addr]
    exact (wholeLo i (cap i hi)).trans (decide_eq_decide.mpr (by omega))
  · intro i hi
    let z:=Aj+Int.ofNat i
    have eq:=kept z
    change slotLo (old (y.tapeA z))=decide (i=0)
    rw [show old (y.tapeA z)=old (c.tapeA z) from eq]
    unfold slotLo
    have f:texActualLateCodeThreeOldNavMaterial hN hw ha hA (old (c.tapeA z))=texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z):=
      (texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp (c.tapeA z)).1
    rw [f]
    exact wholeLo i (cap i (by omega))
  · intro i hi
    let z:=Aj+Int.ofNat i
    have eq:=kept z
    change slotShortLo (old (y.tapeA z))=decide (i=0)
    rw [show old (y.tapeA z)=old (c.tapeA z) from eq]
    unfold slotShortLo
    have f:texActualLateCodeThreeOldShortMaterial ha hA (old (c.tapeA z))=texActualDetectorFixedShortRead hp ha hA (c.tapeA z):=
      (texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp (c.tapeA z)).2
    rw [f]
    exact shortLo i hi
  · intro i hi
    let z:=Aj+Int.ofNat i
    have eq:=kept z
    change slotShortHi (old (y.tapeA z))=decide (i+1=m)
    rw [show old (y.tapeA z)=old (c.tapeA z) from eq]
    unfold slotShortHi
    have f:texActualLateCodeThreeOldShortMaterial ha hA (old (c.tapeA z))=texActualDetectorFixedShortRead hp ha hA (c.tapeA z):=
      (texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp (c.tapeA z)).2
    rw [f]
    exact shortHi i hi

end TwoTapes.Physical.Preparation
