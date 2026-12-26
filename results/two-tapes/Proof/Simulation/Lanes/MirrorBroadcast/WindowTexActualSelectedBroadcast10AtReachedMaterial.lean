module
public import WindowTexActualSelectedBroadcast10Material
public import WindowTexActualSelectedBroadcastMirrorChartAndClockMaterial
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected broadcast bank on the literal zero view
of the reached global Reflect36 endpoint. Exact real reflected
B fields, genuine allocated A chart, and all ownership grants
are used; the original bill is proved against the actual tile count. -/
theorem texActualSelectedBroadcast10AtReachedMaterial {q a p k g b r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (hg : 0<r) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (filler : Fin g)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (A1 B0 : Int) (K m used N L : Nat) (mp : 0<m) (Kroom : 8≤K)
    (layout : L=(N+2)*m) (atA2 : x.headA=A1+Int.ofNat (K*m))
    (atB : x.headB=B0+Int.ofNat (m-1))
    (sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2) (x.tapeA (x.headA+Int.ofNat (j*(K*m))))=
      (if j=N then (1:Fin 2) else 0))
    (ink : ∀ i<m,let w:=x.tapeB (B0+Int.ofNat (m-1-i))
      @texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane=(filler,decide (i<used)) ∧
      rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i=0) ∧
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i+1=m))
    (whole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA (x.headA+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m))
    (originChart : ∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (x.tapeA (A1+Int.ofNat i))=decide (i=0))
    (firstHigh : ∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m))
    (ownsA ownsB writeA : Int → Prop)
    (leaseA : ∀ i≤(N+1)*(K*m),ownsA (A1+Int.ofNat i))
    (scratch : ∀ j<N,∀ i<m,writeA (x.headA+Int.ofNat (j*(K*m)+i)))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress x.headB .left i)) :
    let prefB:=texActualSelectedBroadcastMirrorPrefixMaterial hg hp hd hh hr E lane
    let highB:=fun w=>rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
    let lowB:=fun w=>rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
    let T:=texActualSelectedBroadcast10TableMaterial h0 hN hw ha hA hp E lane prefB highB lowB
    let seed:=phaseSpliceView (0:Fin 10) x
    let paid:=N*(K*m+m+3)+1+((N+1)*(K*m)+1+K*m+1)
    let y:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 9 ownsA ownsB ∧ paid≤(2*K+4)*L ∧
    y.headA=x.headA ∧ y.headB=x.headB ∧ y.tapeB=x.tapeB ∧
    (∀ j<N,∀ i<m,let w:=y.tapeA (x.headA+Int.ofNat (j*(K*m)+i))
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane=
        ((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (x.tapeA (x.headA+Int.ofNat (j*(K*m)+i))) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0) ∧
    (∀ j≤N,stationarySlotPayload (by decide : 0<2) (y.tapeA (x.headA+Int.ofNat (j*(K*m))))=
      (if j=N then (1:Fin 2) else 0)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z) ∧
      texActualSelectedBroadcastOlderBitsMaterial (y.tapeA z)=texActualSelectedBroadcastOlderBitsMaterial (x.tapeA z)) ∧
    (∀ z,(∀ j<N,∀ i<m,z≠x.headA+Int.ofNat (j*(K*m)+i)) → y.tapeA z=x.tapeA z) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum
      (h:=TexActualDetectorDeepRawA a) hp E (y.tapeA z) j=
      texEpochIncomingSlotDatum hp E (x.tapeA z) j) := by
  intro prefB highB lowB T seed paid y
  let c:=phaseSpliceView (0:Fin 6) x
  have room : m≤K*m := by
    have h : 1*m≤K*m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.one_mul] at h
    exact h
  have mirror : ∀ i<m,let w:=c.tapeB (signedRulerAddress c.headB .left i)
      prefB w=decide (i<used) ∧ highB w=decide (i=0) ∧ lowB w=decide (i+1=m) :=
    texActualSelectedBroadcastMirrorChartMaterial hg hb hp hB hd hh hr E lane filler B0 x.headB m used mp atB x.tapeB ink
  obtain ⟨cut,rest⟩:=texActualSelectedBroadcast10MeasuredMaterial h0 hN hw ha hA hp E lane prefB highB lowB
    c A1 m used (K*m) N mp room rfl atA2 sentinel mirror whole originChart firstHigh ownsA ownsB writeA leaseA scratch leaseB
  have bound : paid≤(2*K+4)*L := texActualSelectedBroadcast10ClockCapMaterial K m N L mp layout
  exact ⟨cut,bound,rest⟩

end TwoTapes.Physical.Preparation
