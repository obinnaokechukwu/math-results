module
public import WindowTexActualSelectedAnyLaneReachMirrorMaterial
public import WindowTexActualFirstReflectAChartsMaterial
public import WindowTexActualSelectedFirstReflect36Material
public import WindowTexActualSelectedAnyLaneReflectInputChartsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine current lane mirror-reach endpoint immediately runs
actual Reflect36 on its own reached tape. The read-only reach
receipt supplies rcPose; splitting the earlier combined proof
keeps the native resource cap intact. The
inherited physical first short, nav and origin flow through actual
order protection; no second input or future reflection is elected.
Actual B short ruler and true unique mirror chart are independent. -/
theorem texActualSelectedAnyLaneReflectAtReachedMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hg : 0<r) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (order : Configuration 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (rc : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (before : Int→Fin (TexActualSuccessShiftA p a))
    (A1 Bc B0 : Int) (K L m used : Nat) (mp : 0<m) (fit : m≤L) (usedFit : used≤m) (Kroom : 8≤K)
    (rcPose : rc=⟨0,order.tapeA,order.tapeB,A1,Bc-2⟩)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (short : ∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA (before (A1+Int.ofNat i)))=decide (i=0))
    (origin : ∀ i≤6*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (before (A1+Int.ofNat i))=decide (i=0))
    (whole : ∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (before (A1+Int.ofNat i))))=decide (i+1=K*m))
    (orderProtected : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (order.tapeA z)=
      texEpochIncomingSlotProtected hp (before z))
    (orderTemplate : ∀ i<m,let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
      let w:=order.tapeA (A1+Int.ofNat i)
      F.pref w=decide (i<used) ∧ F.cap w=decide (i+1=m))
    (mirrorChart : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (order.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m))
    (ownsA ownsB writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i) ∧ writesA (A1+Int.ofNat i))
    (deposit : ∀ i<m,ownsB (B0+Int.ofNat i) ∧ writesB (B0+Int.ofNat i))
    (long : 2*m≤L) :
    let reflect:=texActualSelectedFirstReflect36TableMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
    let reflectSeed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 28 (phaseSpliceOldCfg 2 rc))
    let reflectPaid:=20*m+K*m+3
    let y:=run reflect reflectSeed reflectPaid
    TexEpochMeasuredBankCut reflect reflectSeed reflectPaid 35 ownsA ownsB ∧ reflectPaid≤(K+12)*L ∧
    y.headA=A1+Int.ofNat (K*m) ∧ y.headB=B0+Int.ofNat (m-1) ∧
    (∀ i<m,let w:=y.tapeB (B0+Int.ofNat (m-1-i))
      @texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane=(filler,decide (i<used)) ∧
      rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i=0) ∧
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i+1=m)) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (A1+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (order.tapeA z)) ∧
    (∀ z,(∀ i≤6*m,z≠A1+Int.ofNat i)→y.tapeA z=order.tapeA z) ∧
    (∀ z,@texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      @texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (order.tapeB z))) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (order.tapeB z)) ∧
    (∀ j≠lane,∀ z,@texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) j=
      @texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (order.tapeB z)) j) ∧
    (∀ z,(∀ i<m,z≠B0+Int.ofNat i)→y.tapeB z=order.tapeB z) := by
  intro reflect reflectSeed reflectPaid y
  have widthRoom : K*m<K*L := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have rRoom : 6*m<K*m := by
    have h:=Nat.mul_le_mul_right m Kroom
    omega
  have rA : rc.tapeA=order.tapeA := congrArg Configuration.tapeA rcPose
  have rB : rc.tapeB=order.tapeB := congrArg Configuration.tapeB rcPose
  have rHead : rc.headA=A1 := congrArg Configuration.headA rcPose
  have rHigh : rc.headB=Bc-2 := congrArg Configuration.headB rcPose
  obtain ⟨readShort,readOrigin,readWhole⟩:=texActualSelectedAnyLaneReflectInputChartsMaterial
    h0 hN hw ha hA hp order rc before A1 Bc K m rcPose short origin whole orderProtected
  obtain ⟨cut,aPose,bPose,ink,cap,rawA,outA,rawB,guide,other,outB⟩:=texActualSelectedFirstReflect36MeasuredMaterial
    h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler rc B0 m used (K*m) mp usedFit rRoom (congrArg Configuration.state rcPose)
    (rHigh.trans shortHigh.symm)
    (fun i h=>by rw [rA,rHead]; exact orderTemplate i h)
    readShort
    readOrigin
    (fun i h=>by rw [rB]; exact mirrorChart i h)
    readWhole
    ownsA ownsB writesA writesB
    (fun i h=>by rw [rHead]; exact (parentA i (h.trans_lt widthRoom)).1)
    (fun i h=>by rw [rHead]; exact (parentA i ((h.trans_lt rRoom).trans widthRoom)).2)
    deposit
  have paidClock : reflectPaid≤(K+12)*L := by
    have mBound : K*m≤K*L := Nat.mul_le_mul_left _ fit
    dsimp [reflectPaid]; rw [Nat.add_mul]; omega
  refine ⟨cut,paidClock,?_,?_,ink,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [aPose,rHead]
  · exact bPose.trans (rHigh.trans shortHigh.symm)
  · intro i h
    have t:=cap i h
    rw [rHead] at t
    exact t
  · intro z
    have t:=rawA z
    rw [rA] at t
    exact t
  · intro z away
    have t:=outA z (fun i hi=>by rw [rHead]; exact away i hi)
    rw [rA] at t
    exact t
  · intro z
    have t:=rawB z
    rw [rB] at t
    exact t
  · intro z
    have t:=guide z
    rw [rB] at t
    exact t
  · intro j ne z
    have t:=other j ne z
    rw [rB] at t
    exact t
  · intro z no
    have t:=outB z no
    rw [rB] at t
    exact t

end TwoTapes.Physical.Preparation
