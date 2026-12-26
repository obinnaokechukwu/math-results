module
public import WindowTexActualSelectedBroadcastAllSlotsMaterial
public import WindowTexActualSelectedBroadcastReturnToSecondSlotMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual fixed broadcast then true A2 renewal. The reflected
B mirror remains parked at its genuine high throughout. -/
def texActualSelectedBroadcast10TableMaterial {a p k g b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (prefB highB lowB : Fin b → Bool) :
    Table 10 (TexActualSuccessShiftA p a) b :=
  phaseSpliceTable (texActualSelectedBroadcastCohortTableMaterial hN hw ha hA hp E lane prefB highB lowB)
    (texActualSelectedBroadcastReturnToSecondSlotTableMaterial (b:=b) h0 hN hw ha hA hp) (5:Fin 6) (0:Fin 4)

/-- Actual broadcast of the single reflected template across
all ordinary slots, then real rewind and advance to A2. The
number N is ghost only; the physical loop stops on the actual
last-child sentinel. All slot1 raw words are exterior, so the
inclusive W stage cap authored beforehand is still present. -/
theorem texActualSelectedBroadcast10MeasuredMaterial {a p k g b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (prefB highB lowB : Fin b → Bool)
    (c : Configuration 6 (TexActualSuccessShiftA p a) b)
    (A1 : Int) (m used width N : Nat) (mp : 0<m) (room : m≤width) (entry : c.state=0)
    (atA2 : c.headA=A1+Int.ofNat width)
    (sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat (j*width)))=
      (if j=N then (1:Fin 2) else 0))
    (mirror : ∀ i<m,let y:=c.tapeB (signedRulerAddress c.headB .left i)
      prefB y=decide (i<used) ∧ highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (whole : ∀ j<N,∀ i<width,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA (c.headA+Int.ofNat (j*width+i)))))=decide (i+1=width))
    (originChart : ∀ i≤(N+1)*width,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (firstHigh : ∀ i<width,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA (A1+Int.ofNat i))))=decide (i+1=width))
    (ownsA ownsB writeA : Int → Prop)
    (leaseA : ∀ i≤(N+1)*width,ownsA (A1+Int.ofNat i))
    (scratch : ∀ j<N,∀ i<m,writeA (c.headA+Int.ofNat (j*width+i)))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB .left i)) :
    let T:=texActualSelectedBroadcast10TableMaterial h0 hN hw ha hA hp E lane prefB highB lowB
    let seed:=phaseSpliceOldCfg 4 c
    let paid:=N*(width+m+3)+1+((N+1)*width+1+width+1)
    let y:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 9 ownsA ownsB ∧
    y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ j<N,∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat (j*width+i))
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane=
        ((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (c.tapeA (c.headA+Int.ofNat (j*width+i))) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0) ∧
    (∀ j≤N,stationarySlotPayload (by decide : 0<2) (y.tapeA (c.headA+Int.ofNat (j*width)))=
      (if j=N then (1:Fin 2) else 0)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z) ∧
      texActualSelectedBroadcastOlderBitsMaterial (y.tapeA z)=texActualSelectedBroadcastOlderBitsMaterial (c.tapeA z)) ∧
    (∀ z,(∀ j<N,∀ i<m,z≠c.headA+Int.ofNat (j*width+i)) → y.tapeA z=c.tapeA z) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum
      (h:=TexActualDetectorDeepRawA a) hp E (y.tapeA z) j=
      texEpochIncomingSlotDatum hp E (c.tapeA z) j) := by
  intro T seed paid y
  let broadcast:=texActualSelectedBroadcastCohortTableMaterial hN hw ha hA hp E lane prefB highB lowB
  let rewind:=texActualSelectedBroadcastReturnToSecondSlotTableMaterial (b:=b) h0 hN hw ha hA hp
  let firstPaid:=N*(width+m+3)+1
  let v:=run broadcast c firstPaid
  have aGrant (i : Nat) (hi : i≤N*width) : ownsA (c.headA+Int.ofNat i) := by
    rw [atA2,Int.add_assoc]
    have cast : Int.ofNat width+Int.ofNat i=Int.ofNat (width+i) := (Int.natCast_add width i).symm
    rw [cast]
    apply leaseA
    rw [Nat.succ_mul N width]
    omega
  obtain ⟨early,hit,atA,atB,heldB,ink,flags,nav,others,exterior,visits⟩:=
    texActualSelectedBroadcastAllSlotsMaterial h0 hN hw ha hA hp E lane prefB highB lowB
      c m used width N mp room entry sentinel mirror whole ownsA ownsB writeA aGrant scratch leaseB
  have cut1 : TexEpochMeasuredBankCut broadcast c firstPaid 5 ownsA ownsB := ⟨early,hit,visits⟩
  let r1:=phaseSpliceView (0:Fin 4) v
  have pose : r1.headA=A1+Int.ofNat ((N+1)*width) := by
    change v.headA=_
    rw [atA,atA2,Int.add_assoc]
    have cast : Int.ofNat width+Int.ofNat (N*width)=Int.ofNat (width+N*width) := (Int.natCast_add width (N*width)).symm
    rw [cast,Nat.succ_mul N width,Nat.add_comm width (N*width)]
  have reachedOrigin (i : Nat) (hi : i≤(N+1)*width) : texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (r1.tapeA (A1+Int.ofNat i))=decide (i=0) := by
    change texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (v.tapeA (A1+Int.ofNat i))=_
    unfold texActualRetainedOriginReadMaterial at originChart ⊢
    rw [(nav (A1+Int.ofNat i)).1]
    exact originChart i hi
  have reachedHigh (i : Nat) (hi : i<width) : rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (r1.tapeA (A1+Int.ofNat i))))=decide (i+1=width) := by
    change rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (v.tapeA (A1+Int.ofNat i))))=_
    rw [(nav (A1+Int.ofNat i)).1]
    exact firstHigh i hi
  have park : ownsB r1.headB := by
    change ownsB v.headB
    rw [atB]
    simpa [signedRulerAddress] using leaseB 0 mp
  let secondPaid:=(N+1)*width+1+width+1
  obtain ⟨rEarly,rPose,rVisits⟩:=texActualSelectedBroadcastReturnToSecondSlotMaterial h0 hN hw ha hA hp r1 rfl A1 width N
    (by omega) pose reachedOrigin reachedHigh ownsA ownsB leaseA park
  have cut2 : TexEpochMeasuredBankCut rewind r1 secondPaid 3 ownsA ownsB :=
    ⟨rEarly,congrArg Configuration.state rPose,rVisits⟩
  obtain ⟨wholeCut,wholePose⟩:=texEpochMeasuredBankAppend broadcast rewind c firstPaid secondPaid
    (5:Fin 6) 0 3 ownsA ownsB cut1 cut2 (by dsimp [secondPaid]; omega)
  have final : y=⟨9,v.tapeA,c.tapeB,c.headA,c.headB⟩ := by
    have mounted : y=phaseSpliceNewCfg 6 (run rewind r1 secondPaid) := wholePose
    rw [mounted,rPose]
    change (⟨9,v.tapeA,v.tapeB,A1+Int.ofNat width,v.headB⟩ : Configuration 10 _ _)=_
    rw [heldB,←atA2,atB]
  refine ⟨wholeCut,congrArg Configuration.headA final,congrArg Configuration.headB final,
    congrArg Configuration.tapeB final,?_,?_,?_,?_,?_⟩
  · rw [final]; exact ink
  · rw [final]; exact flags
  · rw [final]; exact nav
  · rw [final]; exact exterior
  · rw [final]; exact others

end TwoTapes.Physical.Preparation
