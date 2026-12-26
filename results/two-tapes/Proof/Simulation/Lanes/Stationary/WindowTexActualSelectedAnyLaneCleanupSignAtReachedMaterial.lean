module
public import WindowTexActualEnlargedFirstCleanupFromBroadcastMaterial
public import WindowTexActualFirstSignShortChartCustodyMaterial
public import WindowTexActualEnlargedAnyLaneSignAtReachedMaterial
public import WindowTexActualEnlargedFirstSignGrantsAndClockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine current lane's attained broadcast endpoint executes
actual cleanup+rewind4 followed by its real uniform sign bank.
The sign's physical short and W-left/high charts are derived from
the measured order/reflect/broadcast and cleanup fields; earlier
sign bits are allowed. The only optional clear is the actual last
lane's mirror field. Both native tables and exact clocks are used. -/
theorem texActualSelectedAnyLaneCleanupSignAtReachedMaterial {q p a b k r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) (negative : Bool)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (A1 Bp : Int) (K s u m L N : Nat)
    (kp : 0<k) (mp : 0<m) (up : 0<u) (uScale : u≤2*m) (two : 2*m≤L) (header : s+1≤L) (Kroom : 8≤K)
    (before order mirror reflected : Int→Fin (TexActualSuccessShiftA p a))
    (beforeB reflectedB : Int→Fin (TexEpochRecordGuideSize r*b))
    (atA : x.headA=A1+Int.ofNat (K*m))
    (short : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (before (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (orderProtected : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (order z)=
      texEpochIncomingSlotProtected hp (before z))
    (mirrorEcho : mirror=order)
    (reflectRaw : ∀ z,stationarySlotOld (by decide : 0<2) (reflected z)=
      stationarySlotOld (by decide : 0<2) (mirror z))
    (origin : ∀ i≤K*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (reflected (A1+Int.ofNat i))=decide (i=0))
    (navHeld : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z))
    (broadcastExterior : ∀ z,(∀ j<N,∀ i<m,z≠x.headA+Int.ofNat (j*(K*m)+i))→x.tapeA z=reflected z)
    (reflectGuide : ∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (reflectedB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (beforeB z))
    (broadcastEcho : x.tapeB=reflectedB)
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i≤K*m,ownsA (A1+Int.ofNat i)) :
    let n:=k+10
    let S:=n+15
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((n+2)*m)
    let high:=Bc-2
    x.headB=high →
    (∀ z,W≤z→z<high→texEpochRecordLeftRead hg (beforeB z)=decide (z=W)) →
    (∀ i≤6*m,texEpochLaneGuideRead G hg (beforeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) →
    (∀ z,Bp≤z→z<Bp+Int.ofNat (S*L) → ownsB z∧writesB z) →
    let lastLane:=decide (lane.val+1=k)
    let cleanTable:=texActualSelectedFirstCleanupRewindTableMaterial (b:=b) h0 hN hw ha hA hp G hg lastLane
    let cleanSeed:=phaseSpliceView (0:Fin 4) x
    let cleanPaid:=1+(K*m+1)
    let cleaned:=run cleanTable cleanSeed cleanPaid
    let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let signTable:=texActualFirstSignUniformTableMaterial G hg negative lo hi lane
    let signSeed:=phaseSpliceView (⟨0,by omega⟩ : Fin (19+k)) cleaned
    let signPaid:=(n+12)*m+lane.val+2
    let stop : Fin (19+k):=⟨19+k-1,by omega⟩
    let out:=run signTable signSeed signPaid
    let sign:=W+Int.ofNat (8*m+1+lane.val)
    TexEpochMeasuredBankCut cleanTable cleanSeed cleanPaid 3 ownsA ownsB ∧ cleanPaid≤(K+1)*L ∧
    TexEpochMeasuredBankCut signTable signSeed signPaid stop ownsA ownsB ∧ signPaid≤(n+k+13)*L ∧
    out.headA=A1 ∧ out.headB=sign ∧ out.tapeA=x.tapeA ∧
    (∀ z,z≠high → cleaned.tapeB z=x.tapeB z) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (cleaned.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z)) ∧
    (lastLane=true → texEpochRecordLeftRead hg (cleaned.tapeB high)=false ∧ ∀ j,texEpochLaneGuideRead G hg (cleaned.tapeB high) j=false) ∧
    (lastLane=false → cleaned.tapeB=x.tapeB) ∧
    texEpochLaneGuideRead G hg (out.tapeB sign) (Fin.last k)=negative ∧
    (∀ z,z≠sign → out.tapeB z=cleaned.tapeB z) ∧
    (∀ z,∀ i,i≠Fin.last k→texEpochLaneGuideRead G hg (out.tapeB z) i=texEpochLaneGuideRead G hg (cleaned.tapeB z) i) ∧
    (∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (cleaned.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (cleaned.tapeB z)) := by
  intro n S W Bc high atHigh wLeft wHigh rect lastLane cleanTable cleanSeed cleanPaid cleaned lo hi signTable signSeed signPaid stop out sign
  obtain ⟨room,bGrant,_,_,_,_⟩:=texActualEnlargedFirstSignGrantsAndClockMaterial Bp k K s u m L lane.val
    kp lane.isLt mp up uScale two header ownsB writesB rect
  have roomHere : W+Int.ofNat (6*m)<high := room
  have wHighLe : W≤high := (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))).trans (le_of_lt roomHere)
  have park : ownsB x.headB := by rw [atHigh]; exact bGrant high wHighLe le_rfl
  have write : lastLane=true → writesB x.headB := by
    intro _
    rw [atHigh]
    have shift : Bp≤high := by
      have loW : Bp≤W := by dsimp [W]; omega
      exact loW.trans (le_of_lt (lt_of_le_of_lt (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))) room))
    have bound : high<Bp+Int.ofNat (S*L) := by
      have geo:=texActualEnlargedLocalArenaGeometryMaterial Bp k K s u m L lane.val kp lane.isLt mp up uScale two header
      have endRect : Bc+Int.ofNat (S*m)≤Bp+Int.ofNat (S*L) := geo.2.2.2.2.2.2.1
      have cast : (0:Int)<Int.ofNat (S*m) := Int.ofNat_lt.mpr (Nat.mul_pos (by dsimp [S,n]; omega) mp)
      dsimp only [high]
      omega
    exact (rect high shift bound).2
  obtain ⟨cleanCut,cleanClock,aPose,bPose,sameA,cleanExterior,cleanRaw,cleanClear,cleanEcho⟩:=
    texActualEnlargedFirstCleanupFromBroadcastMaterial h0 hN hw ha hA hp G hg lastLane x A1 K m L mp two atA
      reflected origin navHeld ownsA ownsB writesB leaseA park write
  let c:=phaseSpliceView (0:Fin 2) cleaned
  have cleanHigh : c.headB=high := bPose.trans atHigh
  have cleanA : c.tapeA=x.tapeA := sameA
  have aShort:=texActualFirstSignShortChartCustodyMaterial hp ha hA A1 K m N Kroom
    before order mirror reflected x.tapeA c.tapeA short orderProtected mirrorEcho reflectRaw
    (fun z h=>broadcastExterior z (by rw [atA]; exact h)) cleanA
  have wLeftNow (z : Int) (l : W≤z) (h : z<high) :
      texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W) := by
    have cell : c.tapeB z=x.tapeB z := cleanExterior z (by rw [atHigh]; exact ne_of_lt h)
    rw [cell,broadcastEcho]
    have field : texEpochRecordLeftRead hg (reflectedB z)=texEpochRecordLeftRead hg (beforeB z) := by
      unfold texEpochRecordLeftRead
      rw [reflectGuide]
    exact field.trans (wLeft z l h)
  have wHighNow (i : Nat) (h : i≤6*m) :
      texEpochLaneGuideRead G hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m) := by
    have far : W+Int.ofNat i<high := (Int.add_le_add_left (Int.ofNat_le.mpr h) W).trans_lt room
    have cell : c.tapeB (W+Int.ofNat i)=x.tapeB (W+Int.ofNat i) :=
      cleanExterior _ (by rw [atHigh]; exact ne_of_lt far)
    rw [cell,broadcastEcho]
    have field : texEpochLaneGuideRead G hg (reflectedB (W+Int.ofNat i)) (Fin.last k)=
        texEpochLaneGuideRead G hg (beforeB (W+Int.ofNat i)) (Fin.last k) := by
      unfold texEpochLaneGuideRead texEpochRecordGuideRead
      rw [reflectGuide]
    exact field.trans (wHigh i h)
  have cleanAtA : c.headA=A1 := aPose
  obtain ⟨signCut,signClock,signA,signB,signTape,signRead,signExterior,signOther,signLeft,signRaw⟩:=
    texActualEnlargedAnyLaneSignAtReachedMaterial G hg negative lo hi c rfl Bp K s u m L lane
      kp mp up uScale two header ownsA ownsB writesB cleanHigh wLeftNow wHighNow
      (fun i h=>by rw [cleanAtA]; exact aShort i h)
      (fun i h=>by rw [cleanAtA]; exact leaseA i (by
        have le : 1*m≤K*m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.one_mul] at le
        omega)) rect
  have cleanSeedEq : phaseSpliceOldCfg 2 (phaseSpliceView (0:Fin 2) x)=cleanSeed := rfl
  have actualSignSeed : (⟨⟨0,by omega⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration (19+k) _ _)=signSeed := rfl
  refine ⟨?_,cleanClock,?_,signClock,signA.trans cleanAtA,signB,signTape.trans cleanA,?_,cleanRaw,?_,cleanEcho,
    signRead,signExterior,signOther,signLeft,signRaw⟩
  · rw [←cleanSeedEq]; exact cleanCut
  · rw [←actualSignSeed]; exact signCut
  · intro z ne
    exact cleanExterior z (by rw [atHigh]; exact ne)
  · intro yes
    change texEpochRecordLeftRead hg ((run cleanTable cleanSeed cleanPaid).tapeB high)=false ∧
      ∀ j,texEpochLaneGuideRead G hg ((run cleanTable cleanSeed cleanPaid).tapeB high) j=false
    rw [←cleanSeedEq]
    simpa only [atHigh] using cleanClear yes

end TwoTapes.Physical.Preparation
