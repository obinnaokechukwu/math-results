module
public import WindowTexActualSelectedCleanFirstIngressNarrowAExteriorMaterial
public import WindowTexActualSelectedCleanStartupFirstIngressThenResetParentCustodyMirrorMaterial
public import WindowTexActualFirstReturnSelectedCue79RawExteriorMaterial
public import WindowTexActualSelectedFirstOrderMeasuredMaterial
public import WindowTexActualProducingReflectPhysicalEndMaterial
public import WindowTexActualRetainedCapturesAndRewindsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Transport the actual startup's one reverse-authored outer
sentinel to the attained Reflect36 slot2. Only the genuine
first-slot scratch and strict child region can change it;
the later ordinary slots and last-slot low remain outside
all such writes. The original physical navigation word on
that exterior is held as well. N counts ordinary later slots
with the real final marker at j=N, not a runtime counter. -/
theorem texActualFirstBroadcastSentinelChartMaterial {a p : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (A1 producerHead : Int) (K m slots N : Nat) (mp : 0<m) (Kroom : 8≤K) (slotCount : slots=N+2)
    (startup child reset cue order mirror reflected : Int→Fin (2*TexSelectedAllocatorFullA p a))
    (producerPose : producerHead=A1+Int.ofNat (slots*(K*m)-1))
    (flag : ∀ i<slots*(K*m),stationarySlotPayload (by decide : 0<2) (startup (producerHead-Int.ofNat i))=
      if i=K*m-1 then (1:Fin 2) else 0)
    (ingressExterior : ∀ z,z<A1 ∨ A1+Int.ofNat (4*m)<z → child z=startup z)
    (resetExterior : ∀ z,z<A1 ∨ A1+Int.ofNat (K*m)≤z → reset z=child z)
    (cueFlag : ∀ z,stationarySlotPayload (by decide : 0<2) (cue z)=stationarySlotPayload (by decide : 0<2) (reset z))
    (cueNav : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (cue z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (reset z))
    (orderProtected : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (order z)=
      texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (cue z))
    (mirrorEcho : mirror=order)
    (reflectExterior : ∀ z,(∀ i≤6*m,z≠A1+Int.ofNat i) → reflected z=mirror z) :
    let width:=K*m
    let A2:=A1+Int.ofNat width
    (∀ j≤N,stationarySlotPayload (by decide : 0<2) (reflected (A2+Int.ofNat (j*width)))=
      if j=N then (1:Fin 2) else 0) ∧
    (∀ z,A2≤z → texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (startup z)) := by
  intro width A2
  have mul : 8*m≤K*m := Nat.mul_le_mul_right m Kroom
  have widthPos : 0<width := by change 0<K*m; omega
  have room4 : 4*m<width := by change 4*m<K*m; omega
  have room6 : 6*m<width := by change 6*m<K*m; omega
  have childHeld (z : Int) (hz : A2≤z) : reset z=startup z := by
    have hi : A1+Int.ofNat (4*m)<z := by
      change A1+Int.ofNat width≤z at hz
      simp only [Int.ofNat_eq_natCast] at hz ⊢
      omega
    exact (resetExterior z (Or.inr hz)).trans (ingressExterior z (Or.inr hi))
  have mirrorHeld (z : Int) (hz : A2≤z) : reflected z=order z := by
    have outside (i : Nat) (hi : i≤6*m) : z≠A1+Int.ofNat i := by
      change A1+Int.ofNat width≤z at hz
      simp only [Int.ofNat_eq_natCast] at hz ⊢
      omega
    rw [reflectExterior z outside,mirrorEcho]
  have outerHeld (z : Int) : stationarySlotPayload (by decide : 0<2) (order z)=
      stationarySlotPayload (by decide : 0<2) (cue z) := by
    have field:=congrArg (fun t=>t.2.2) (orderProtected z)
    change texOriginalDirectEndpointBit (texOriginalDirectActualAFieldOrder hp (order z))=
      texOriginalDirectEndpointBit (texOriginalDirectActualAFieldOrder hp (cue z)) at field
    rw [texOriginalDirectActualAFieldOrderEndpoint,texOriginalDirectActualAFieldOrderEndpoint] at field
    exact field
  have startupFlag (j : Nat) (hj : j≤N) :
      stationarySlotPayload (by decide : 0<2) (startup (A2+Int.ofNat (j*width)))=
        if j=N then (1:Fin 2) else 0 := by
    let offset:=(j+1)*width
    let len:=slots*width
    let i:=len-1-offset
    have offsetLt : offset<len := Nat.mul_lt_mul_of_pos_right (by omega) widthPos
    have iLt : i<len := by change len-1-offset<len; omega
    have addOffset : offset=j*width+width := by
      unfold offset
      rw [Nat.add_mul,Nat.one_mul]
    have add2 : (j+2)*width=offset+width := by
      change (j+2)*width=(j+1)*width+width
      rw [show j+2=j+1+1 by omega,Nat.add_mul,Nat.one_mul]
    have sameAddr : producerHead-Int.ofNat i=A2+Int.ofNat (j*width) := by
      rw [producerPose]
      change A1+Int.ofNat (len-1)-Int.ofNat i=A1+Int.ofNat width+Int.ofNat (j*width)
      simp only [Int.ofNat_eq_natCast]
      have sum : i+offset=len-1 := by change len-1-offset+offset=len-1; omega
      omega
    have matchFlag : i=width-1 ↔ j=N := by
      constructor
      · intro eq
        by_contra no
        have lt : j+2<slots := by omega
        have prodLt : (j+2)*width<len := Nat.mul_lt_mul_of_pos_right lt widthPos
        rw [add2] at prodLt
        change len-1-offset=width-1 at eq
        omega
      · intro eq
        have se : slots=j+2 := by omega
        have lenEq : len=offset+width := by
          change slots*width=offset+width
          rw [se,add2]
        change len-1-offset=width-1
        omega
    rw [←sameAddr]
    have h:=flag i iLt
    change stationarySlotPayload (by decide : 0<2) (startup (producerHead-Int.ofNat i))=(if i=width-1 then 1 else 0) at h
    rw [h]
    by_cases eq : j=N
    · rw [ite_eq_left (matchFlag.mpr eq),ite_eq_left eq]
    · rw [ite_eq_right (fun same=>eq (matchFlag.mp same)),ite_eq_right eq]
  refine ⟨?_,?_⟩
  · intro j hj
    let z:=A2+Int.ofNat (j*width)
    have hz : A2≤z := by change A2≤A2+Int.ofNat (j*width); simp only [Int.ofNat_eq_natCast]; omega
    change stationarySlotPayload (by decide : 0<2) (reflected z)=(if j=N then 1 else 0)
    rw [mirrorHeld z hz,outerHeld z,cueFlag z,childHeld z hz]
    exact startupFlag j hj
  · intro z hz
    rw [mirrorHeld z hz]
    have nav:=(texActualMovingStageObserversHeldMaterial hN hw ha hA hp (order z) (cue z) (orderProtected z)).2.1
    exact nav.trans ((cueNav z).trans (congrArg (texActualMovingStageNavReadMaterial hN hw ha hA hp) (childHeld z hz)))

end TwoTapes.Physical.Preparation
