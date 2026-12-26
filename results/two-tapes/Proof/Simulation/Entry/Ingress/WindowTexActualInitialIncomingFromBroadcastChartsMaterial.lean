module
public import WindowTexActualSelectedIncomingObserverFactorsMaterial
public import WindowTexActualSelectedBroadcast10AtReachedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine incoming template observations on the same physical
A2 through the subsequent A-only read/seek and B-only guide writes.
The actual broadcast validity, short ruler and outer sentinel are
the exact readers of the selected incoming24 bank. No ordinary
slot is required when N=0. -/
theorem texActualInitialIncomingFromBroadcastChartsMaterial {a p k g : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (A2 : Int) (width N m used : Nat)
    (reflected broadcast ready : Int→Fin (TexActualSuccessShiftA p a))
    (echo : ready=broadcast)
    (sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (broadcast (A2+Int.ofNat (j*width)))=(if j=N then (1:Fin 2) else 0))
    (ink : ∀ j<N,∀ i<m,let w:=broadcast (A2+Int.ofNat (j*width+i))
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane=
        ((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
          (reflected (A2+Int.ofNat (j*width+i))) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0)
    (whole : ∀ j<N,∀ i<width,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected (A2+Int.ofNat (j*width+i)))))=decide (i+1=width))
    (navHeld : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (broadcast z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z)) :
    (∀ j≤N,texEpochIncomingTemplateStop (h:=TexActualDetectorDeepRawA a) hp
      (ready (A2+Int.ofNat (j*width)))=decide (j=N)) ∧
    (∀ j<N,∀ i<m,let w:=ready (A2+Int.ofNat (j*width+i))
      texEpochIncomingTemplatePrefix (h:=TexActualDetectorDeepRawA a) hp E lane w=decide (i<used) ∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)) ∧
    (0<N→∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA
      (ready (A2+Int.ofNat i)))=decide (i=0)) ∧
    (∀ j<N,∀ i<width,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (ready (A2+Int.ofNat (j*width+i)))))=decide (i+1=width)) := by
  have highBits (l h : Bool) : rulerHighBit (rulerTwoBits l h)=h := by cases l <;> cases h <;> decide
  have lowBits (l h : Bool) : rulerLowBit (rulerTwoBits l h)=l := by cases l <;> cases h <;> decide
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rw [echo,texActualSelectedIncomingStopPhysicalMaterial,sentinel j hj]
    by_cases eq : j=N <;> simp [eq]
  · intro j hj i hi
    have h:=ink j hj i hi
    dsimp only at h ⊢
    rw [echo]
    unfold texEpochIncomingTemplatePrefix
    rw [h.1,h.2.1]
    exact ⟨rfl,highBits _ _⟩
  · intro np i hi
    have h:=(ink 0 np i hi).2.1
    simp only [Nat.zero_mul,Nat.zero_add] at h
    rw [echo,h]
    exact lowBits _ _
  · intro j hj i hi
    rw [echo,navHeld]
    exact whole j hj i hi

end TwoTapes.Physical.Preparation
