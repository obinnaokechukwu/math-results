module
public import WindowTexActualAnyLaneBroadcastChartsMaterial
public import WindowTexActualFirstSignShortChartCustodyMaterial
public import WindowTexActualSelectedInitialSlotStageRewindMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- After the literal comparator, read-only reach, actual reflection
and broadcast, recover actual allocated A charts from the real
protected fields. Reflection authors first slot cap; broadcast
only writes short and datum in later slots. No blanket protected
equality is inferred across these two actual writers. -/
theorem texActualInitialLaneBroadcastAChartCustodyMaterial {a p : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (A1 : Int) (K m N : Nat) (mp : 0<m) (Kroom : 8≤K)
    (before order reflected broadcast : Int→Fin (TexActualSuccessShiftA p a))
    (short : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (before (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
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
    (reflectRaw : ∀ z,stationarySlotOld (by decide : 0<2) (reflected z)=stationarySlotOld (by decide : 0<2) (order z))
    (reflectExterior : ∀ z,(∀ i≤6*m,z≠A1+Int.ofNat i) → reflected z=order z)
    (reflectCap : ∀ i≤6*m,texEpochSlotOneWindowCap (reflected (A1+Int.ofNat i))=decide (i=6*m))
    (broadcastNav : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (broadcast z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z))
    (broadcastExterior : ∀ z,(∀ j<N,∀ i<m,z≠A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)) → broadcast z=reflected z) :
    (∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (reflected (A1+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected (A1+Int.ofNat i))))=decide (i+1=K*m)) ∧
    (∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (reflected (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m)) ∧
    (∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (broadcast (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m)) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (broadcast (A1+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ i≤(N+1)*(K*m),texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp (broadcast (A1+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (broadcast (A1+Int.ofNat i))))=decide (i+1=K*m)) ∧
    (∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (broadcast (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m)) := by
  obtain ⟨_,rWhole,rOrigin,rFirst⟩:=texActualAnyLaneBroadcastChartsMaterial h0 hN hw ha hA hp
    A1 K m N mp Kroom before order order reflected sentinel whole origin firstHigh orderHeld rfl reflectRaw reflectExterior
  have niceShort:=texActualFirstSignShortChartCustodyMaterial hp ha hA A1 K m N Kroom before order order reflected
    broadcast broadcast short orderHeld rfl reflectRaw broadcastExterior rfl
  have w : 8*m≤K*m := Nat.mul_le_mul_right m Kroom
  have room : 6*m<K*m := by omega
  refine ⟨rOrigin,rFirst,rWhole,niceShort,?_,?_,?_,?_⟩
  · intro i h
    have off (j : Nat) (_ : j<N) (t : Nat) (_ : t<m) :
        A1+Int.ofNat i≠A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+t) :=
      ne_of_lt ((Int.add_lt_add_left (Int.ofNat_lt.mpr (h.trans_lt room)) A1).trans_le
        (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))))
    rw [broadcastExterior _ off]
    exact reflectCap i h
  · intro i h
    unfold texActualSelectedInitialSlotOriginMaterial
    rw [broadcastNav]
    exact rOrigin i h
  · intro i h
    rw [broadcastNav]
    exact rFirst i h
  · intro j hj i hi
    rw [broadcastNav]
    exact rWhole j hj i hi

end TwoTapes.Physical.Preparation
