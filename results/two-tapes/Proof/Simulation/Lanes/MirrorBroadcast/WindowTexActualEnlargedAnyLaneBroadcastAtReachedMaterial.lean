module
public import WindowTexActualEnlargedSelectedBroadcastFromPhysicalChartsMaterial
public import WindowTexActualAnyLaneBroadcastChartsMaterial
public import WindowTexActualSelectedBroadcast10AtReachedMaterial
public import WindowTexActualEnlargedFirstBroadcastSentinelChartMaterial
public import WindowTexActualFirstBroadcastNavChartsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual enlarged any-lane selected broadcast on the real attained
Reflect36 endpoint. All later sentinel and navigation charts
are derived from the current attained lane's physical sentinel
and raw nav charts and preceding real field custody. No old
startup byte identity is assumed after earlier lanes.
The literal reflected ink is the true preceding output.
No future physical trace is assumed. -/
theorem texActualEnlargedAnyLaneBroadcastAtReachedMaterial {q a p k g b r : Nat}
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
    (layout : L=(N+2)*m) (atA2 : x.headA=A1+Int.ofNat (K*m)) (atB : x.headB=B0+Int.ofNat (m-1))
    (before order mirror : Int→Fin (TexActualSuccessShiftA p a))
    (priorSentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (before (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0))
    (priorWhole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp
        (before (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m))
    (priorOrigin : ∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (before (A1+Int.ofNat i))=decide (i=0))
    (priorHigh : ∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (before (A1+Int.ofNat i))))=decide (i+1=K*m))
    (orderProtected : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (order z)=
      texEpochIncomingSlotProtected hp (before z))
    (mirrorEcho : mirror=order)
    (reflectRaw : ∀ z,stationarySlotOld (by decide : 0<2) (x.tapeA z)=stationarySlotOld (by decide : 0<2) (mirror z))
    (reflectExterior : ∀ z,(∀ i≤6*m,z≠A1+Int.ofNat i) → x.tapeA z=mirror z)
    (ink : ∀ i<m,let w:=x.tapeB (B0+Int.ofNat (m-1-i))
      @texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane=(filler,decide (i<used)) ∧
      rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i=0) ∧
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i+1=m))
    (ownsA ownsB writeA : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i)∧writeA (A1+Int.ofNat i))
    (shortB : ∀ i<m,ownsB (B0+Int.ofNat i)) :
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
      (h:=TexActualDetectorDeepRawA a) hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (x.tapeA z) j) := by
  intro prefB highB lowB T seed paid y
  obtain ⟨sentinel,whole,origin,firstHigh⟩:=texActualAnyLaneBroadcastChartsMaterial h0 hN hw ha hA hp
    A1 K m N mp Kroom before order mirror x.tapeA priorSentinel priorWhole priorOrigin priorHigh orderProtected mirrorEcho reflectRaw reflectExterior
  have widthPos : 0<K*m := Nat.mul_pos (by omega) mp
  have total : (N+2)*(K*m)=K*L := by rw [layout]; ac_rfl
  have leaseA (i : Nat) (hi : i≤(N+1)*(K*m)) : ownsA (A1+Int.ofNat i) := by
    have room : (N+1)*(K*m)<(N+2)*(K*m) := Nat.mul_lt_mul_of_pos_right (by omega) widthPos
    rw [total] at room
    exact (parentA i (hi.trans_lt room)).1
  have scratch (j : Nat) (hj : j<N) (i : Nat) (hi : i<m) :
      writeA (x.headA+Int.ofNat (j*(K*m)+i)) := by
    have width : m≤K*m := by
      have h:=Nat.mul_le_mul_right m (show 1≤K by omega)
      simpa only [Nat.one_mul] using h
    have bound : (j+1)*(K*m)+i<(N+2)*(K*m) := by
      have h:=Nat.mul_le_mul_right (K*m) (show j+2≤N+2 by omega)
      rw [show j+2=j+1+1 by omega,Nat.add_mul,Nat.one_mul] at h
      omega
    have address : x.headA+Int.ofNat (j*(K*m)+i)=A1+Int.ofNat ((j+1)*(K*m)+i) := by
      rw [atA2]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Nat.add_mul,Nat.one_mul,Int.add_assoc]
      omega
    rw [address]
    rw [total] at bound
    exact (parentA _ bound).2
  have leaseB (i : Nat) (hi : i<m) : ownsB (signedRulerAddress x.headB .left i) := by
    have address : signedRulerAddress x.headB .left i=B0+Int.ofNat (m-1-i) := by
      rw [atB]
      simp only [signedRulerAddress,Motion.delta,Int.ofNat_eq_natCast]
      omega
    rw [address]
    exact shortB _ (by omega)
  exact texActualSelectedBroadcast10AtReachedMaterial h0 hN hw ha hA hp E lane hg hb hB hd hh hr filler
    x A1 B0 K m used N L mp Kroom layout atA2 atB
    (fun j hj=>by rw [atA2]; exact sentinel j hj)
    ink (fun j hj i hi=>by rw [atA2]; exact whole j hj i hi)
    origin firstHigh ownsA ownsB writeA leaseA scratch leaseB

end TwoTapes.Physical.Preparation
