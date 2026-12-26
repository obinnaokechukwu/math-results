module
public import WindowTexActualEpochStationaryRightSeekMaterial
public import WindowTexActualEpochFreshDistributionStart
public import WindowTexActualEpochIncomingCohortRows
public import WindowTexActualEpochEitherTerminalSpliceMaterial
public import WindowTexActualFirstReturnBRecordReadsMaterial
public import WindowTexActualMovingStageObserversMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The current selected physical returned-mark observer is the
actual raw stationary register decoder, not the earlier historic
carrier alias. -/
def texActualSelectedIncomingReturnedMarkMaterial {p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) : Bool :=
  (E (texActualFirstReturnBDataMaterial hp hd hh hr (texEpochRecordGuidePos hg) w) lane).2

/-- Actual selected incoming24 on the concrete current physical
A/B carriers. The original order remains right seek, real
empty-or-positive fresh17, then one actual cohort5. Either
old exit launches the same assign rows. -/
def texActualSelectedIncoming24TableMaterial {a p b k g r : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r)
    (filler : Fin g) (reverse : Bool) :
    Table 24 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let mark:=texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
  let seek:=texEpochActualBRightSeekTable (a:=TexActualSuccessShiftA p a) mark
  let sentinel:=texEpochIncomingTemplateStop (h:=TexActualDetectorDeepRawA a) hp
  let pref:=texEpochIncomingTemplatePrefix (h:=TexActualDetectorDeepRawA a) hp E lane
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let cap:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let high:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let fresh:=texEpochFreshDistributionStartTable sentinel pref low cap reverse
  let assign:=texEpochIncomingCohortTable hp hd hh hr E lane hg pref cap high sentinel filler reverse
  let before:=phaseSpliceTable seek fresh (1:Fin 2) (0:Fin 17)
  texEpochEitherTerminalSplice before assign (4:Fin 19) (18:Fin 19) (0:Fin 5)

theorem texActualSelectedIncomingReturnedSeekMaterial {a p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (q : Nat) (entry : c.state=0)
    (chart : ∀ i≤q,texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (c.tapeB (c.headB+Int.ofNat i))=decide (i=q))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤q,ownsB (c.headB+Int.ofNat i)) :
    ReadOnlyBankRun (texEpochActualBRightSeekTable
      (texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane))
      c (q+1) 1 c.headA (c.headB+Int.ofNat q) ownsA ownsB := by
  have h:=texEpochActualBRightSeek
    (texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane)
    c (q+1) (by omega) entry
    (fun i hi => (chart i (by omega)).trans (decide_eq_decide.mpr (by omega)))
    ownsA ownsB park (fun i hi => lease i (by omega))
  simpa using h

end TwoTapes.Physical.Preparation
