module
public import WindowTexActualSelectedCleanStartupFirstIngressThenResetParentCustodyMirrorMaterial
public import WindowTexActualFirstReturnSelectedCue79RawExteriorMaterial
public import WindowTexActualSelectedFirstOrderMeasuredMaterial
public import WindowTexActualProducingMirrorPhysicalEndMaterial
public import WindowTexActualRetainedCapturesAndRewindsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- All true entering A charts for Reflect36 from the same
actual reset→cue79→order13→read-only mirror approach.
The actual reset authors K*m navigation high and origin,
cue79 holds that selected nav field and rebuilds m short,
order authors F.pref/F.cap and protects selected nav/short,
and the actual mirror approach echoes A. No old parent
second-short chart or inferred endpoint is used. -/
theorem texActualFirstReflectAChartsMaterial {a p k g : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (A1 : Int) (K m used : Nat) (mp : 0<m) (Kroom : 8≤K)
    (reset cue order mirror : Int→Fin (2*TexSelectedAllocatorFullA p a))
    (resetChart : ∀ i<K*m,let w:=reset (A1+Int.ofNat i)
      rulerHighBit (texActualFirstReturnSelectedANavBitsMaterial hN hw ha hA hp w)=decide (i+1=K*m) ∧
      texSelectedAllocatorRawOrigin h0 (texActualFirstReturnSelectedANavWordMaterial hN hw ha hA hp w)=decide (i=0))
    (cueNav : ∀ z,texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (cue z))=
      texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (reset z)))
    (cueShort : ∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA (cue (A1+Int.ofNat i)))=decide (i=0))
    (orderProtected : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (order z)=
      texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (cue z))
    (orderTemplate : ∀ i<m,let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
      let w:=order (A1+Int.ofNat i)
      F.pref w=decide (i<used) ∧ F.cap w=decide (i+1=m))
    (mirrorEcho : mirror=order) :
    6*m<K*m ∧
    (∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (mirror (A1+Int.ofNat i))))=decide (i+1=K*m)) ∧
    (∀ i≤6*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (mirror (A1+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA (mirror (A1+Int.ofNat i)))=decide (i=0)) ∧
    (∀ i<m,let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
      let w:=mirror (A1+Int.ofNat i)
      F.pref w=decide (i<used) ∧ F.cap w=decide (i+1=m)) := by
  have mul : 8*m≤K*m := Nat.mul_le_mul_right m Kroom
  have room : 6*m<K*m := by omega
  have nav (z : Int) : texActualMovingStageNavReadMaterial hN hw ha hA hp (mirror z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (reset z) := by
    rw [mirrorEcho]
    have first:=(texActualMovingStageObserversHeldMaterial hN hw ha hA hp (order z) (cue z) (orderProtected z)).2.1
    have other : texActualMovingStageNavReadMaterial hN hw ha hA hp (cue z)=
        texActualMovingStageNavReadMaterial hN hw ha hA hp (reset z) := cueNav z
    exact first.trans other
  refine ⟨room,?_,?_,?_,?_⟩
  · intro i hi
    rw [nav]
    exact (resetChart i hi).1
  · intro i hi
    unfold texActualRetainedOriginReadMaterial
    rw [nav]
    exact (resetChart i (hi.trans_lt room)).2
  · intro i hi
    rw [mirrorEcho]
    exact ((texActualDetectorFixedShortLowHighFactors hp ha hA).1 _ _ (orderProtected _)).trans (cueShort i hi)
  · intro i hi
    rw [mirrorEcho]
    exact orderTemplate i hi

end TwoTapes.Physical.Preparation
