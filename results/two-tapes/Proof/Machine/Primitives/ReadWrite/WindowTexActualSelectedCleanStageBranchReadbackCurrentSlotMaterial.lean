module
public import WindowTexActualSelectedFirstStageChoiceChartMaterial
public import WindowTexActualSelectedFirstIngressBranchRawReaderChartsMaterial
public import WindowTexActualSelectedShortShelfStaticObserversMaterial
public import WindowTexActualSelectedFirstStageALowTileChartsCurrentSlotMaterial
import Lean.Elab.Tactic.Omega

/- Current physical slot only: original native body consumes only local slot zero
relative to the attained Aj, not an artificial new full 2^u allocation. -/
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Read actual selected branch inputs from the stage's exact protected
A and raw-B equalities. The temporary mirror guide is excluded from
these readers; the original short ruler, independent allocated slot
low, authored Bp guide, corrected shelf and header last survive. These
are observation transports, not a proposed or assumed future branch. -/
theorem texActualSelectedCleanStageBranchReadbackCurrentSlotMaterial {p a b g : Nat}
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<g)
    (beforeA afterA : Int→Fin (2*TexSelectedAllocatorFullA p a))
    (beforeB afterB : Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (Aj Bp Bc : Int) (K m _u e s : Nat) (room : 8≤K) (mp : 0<m)
    (heldA : ∀ z,stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld
      (texOriginalDirectActualAFieldOrder
        (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp (afterA z)))=
      stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld
      (texOriginalDirectActualAFieldOrder
        (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp (beforeA z))))
    (heldB : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (afterB z)=stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z))
    (shortChart : ∀ i<m,rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) (beforeA (Aj+Int.ofNat i)))))=decide (i+1=m))
    (tileChart : ∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (beforeA (Aj+Int.ofNat t))
      rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp w))=decide (t=0))
    (guideChart : ∀ z,Bp≤z → z≤Bc-1 →
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (beforeB z)=
        (if z=Bp ∨ z=Bc-1 then 1 else 0))
    (header : ∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (corrected : ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) :
    let gr:=texEpochRecordGuidePos hg
    let pickHigh:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) w)))
    let lowDecode:=fun (t : Fin 2 × Fin 2 × Fin 2 × Fin p ×
      Fin (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))))=>
      rulerLowBit (unitRulerBits (unitRulerOld hN (unitRulerOld hw (unitRulerOld ha t.2.2.2.2))))
    let slotLow:=fun w=>lowDecode (texActualDonorProtectedMaterial hp hA w)
    let shelf:=fun w=>texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr w)
    (∀ i<m,pickHigh (afterA (Aj+Int.ofNat i))=decide (i+1=m)) ∧
    (∀ i≤4*m,slotLow (afterA (Aj+Int.ofNat i))=decide (i=0)) ∧
    (∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (afterB z)=
      (if z=Bp ∨ z=Bc-1 then 1 else 0)) ∧
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld gr (afterB (Bp+Int.ofNat i))))=decide (i+1=s)) ∧
    ∀ i<e,let w:=shelf (afterB (Bp+Int.ofNat i))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e) := by
  intro gr pickHigh lowDecode slotLow shelf
  refine ⟨texActualSelectedFirstStageChoiceChartMaterial hp hN hw ha hA beforeA afterA Aj m heldA shortChart,?_,?_,?_,?_⟩
  · intro i hi
    let z:=Aj+Int.ofNat i
    have extent : 4*m<K*m := Nat.mul_lt_mul_of_pos_right (by omega : 4<K) mp
    have q:=tileChart i (hi.trans_lt extent)
    have reads:=texActualSelectedFirstStageHeldRawAReadersMaterial hp hN hw ha hA (beforeA z) (afterA z) (heldA z)
    have eq : slotLow (afterA z)=rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp
        (stationarySlotOld (by decide : 0<2) (afterA z)))) :=
      texActualSelectedDonorSlotLowEqMaterial hp hN hw ha hA (afterA z)
    calc
      slotLow (afterA z)=_ := eq
      _=rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp
        (stationarySlotOld (by decide : 0<2) (beforeA z)))) := congrArg (fun w=>rulerLowBit (unitRulerBits w)) reads.2
      _=decide (i=0) := q
  · intro z lo hi
    unfold texRefinedActualFullBpRead
    rw [heldB]
    exact guideChart z lo hi
  · intro i hi
    rw [heldB]
    exact header i hi
  · intro i hi
    change (let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (afterB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e))
    rw [heldB]
    exact corrected i hi

end TwoTapes.Physical.Preparation
