module
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualFirstBroadcastNavChartsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Later lanes reuse the actual current allocated slot charts,
not the first lane's startup byte identity (earlier lanes have
already authored incoming lists). The selected order protects
all physical navigation and outer sentinel fields, the mirror
approach echoes A, and actual reflection only changes the
first-slot outer cap in its 6m+1 span. The next true broadcast
reads exactly the inherited later-slot sentinel and nav. -/
theorem texActualAnyLaneBroadcastChartsMaterial {a p : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (A1 : Int) (K m N : Nat) (mp : 0<m) (Kroom : 8≤K)
    (before order mirror reflected : Int→Fin (TexActualSuccessShiftA p a))
    (sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (before (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0))
    (whole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp
        (before (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m))
    (origin : ∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (before (A1+Int.ofNat i))=decide (i=0))
    (firstHigh : ∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (before (A1+Int.ofNat i))))=decide (i+1=K*m))
    (orderHeld : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (order z)=
      texEpochIncomingSlotProtected hp (before z))
    (mirrorEcho : mirror=order)
    (reflectRaw : ∀ z,stationarySlotOld (by decide : 0<2) (reflected z)=
      stationarySlotOld (by decide : 0<2) (mirror z))
    (reflectExterior : ∀ z,(∀ i≤6*m,z≠A1+Int.ofNat i) → reflected z=mirror z) :
    (∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (reflected (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0)) ∧
    (∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp
        (reflected (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m)) ∧
    (∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (reflected (A1+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected (A1+Int.ofNat i))))=decide (i+1=K*m)) := by
  have nav (z : Int) : texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (before z) := by
    have rawNav : texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z)=
        texActualMovingStageNavReadMaterial hN hw ha hA hp (mirror z) := by
      unfold texActualMovingStageNavReadMaterial
      rw [reflectRaw]
    rw [rawNav,mirrorEcho]
    exact (texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (orderHeld z)).2.1
  have outer (z : Int) : stationarySlotPayload (by decide : 0<2) (order z)=
      stationarySlotPayload (by decide : 0<2) (before z) := by
    have field:=congrArg (fun t=>t.2.2) (orderHeld z)
    change texOriginalDirectEndpointBit (texOriginalDirectActualAFieldOrder hp (order z))=
      texOriginalDirectEndpointBit (texOriginalDirectActualAFieldOrder hp (before z)) at field
    rw [texOriginalDirectActualAFieldOrderEndpoint,texOriginalDirectActualAFieldOrderEndpoint] at field
    exact field
  have mul : 8*m≤K*m := Nat.mul_le_mul_right m Kroom
  have room : 6*m<K*m := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    let z:=A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))
    have away (i : Nat) (h : i≤6*m) : z≠A1+Int.ofNat i := by
      have lo : A1+Int.ofNat i<A1+Int.ofNat (K*m) :=
        Int.add_lt_add_left (Int.ofNat_lt.mpr (h.trans_lt room)) A1
      have hi : A1+Int.ofNat (K*m)≤z :=
        Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
      exact ne_of_gt (lo.trans_le hi)
    change stationarySlotPayload (by decide : 0<2) (reflected z)=_
    rw [reflectExterior z away,mirrorEcho,outer]
    exact sentinel j hj
  · intro j hj i hi
    rw [nav]
    exact whole j hj i hi
  · intro i h
    unfold texActualRetainedOriginReadMaterial
    rw [nav]
    exact origin i h
  · intro i h
    rw [nav]
    exact firstHigh i h

end TwoTapes.Physical.Preparation
