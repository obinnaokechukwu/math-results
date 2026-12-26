module
public import WindowTexActualLateZeroTenCausalOpcodeOldBodyMaterial
public import WindowTexActualSelectedLateStageBranchInputsEnlargedCurrentSlotMaterial
public import WindowTexActualLateZeroTenFieldsFromSeamMaterial
import Lean.Elab.Tactic.Omega

/- Genuine attained current-slot local tile chart, no relative full allocation. -/
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual subsequent stationary child staging, no first-direct
mirror seek. The initial physical B pose is the reached arithmetic
low from the real next-slot short author. Original 15+11n+1 modes;
all required readers follow from the actual raw input charts. -/
theorem texActualSelectedLateZeroOpcodeGuideFromStageEnlargedCurrentSlotMaterial {p a b g gamma : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<g) (kp : 0<W.lanes)
    (E : Fin p≃TexOriginalLogicalRecord W.lanes gamma)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (entry : c.state=0)
    (Aj Bp Bc ALo B0 : Int) (m s L K u : Nat)
    (mp : 0<m) (sp : 0<s) (up:0<u) (room : 8≤K)
    (atA : c.headA=Aj) (atB : c.headB=ALo)
    (layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m))
    (arithEnd : ALo+Int.ofNat (u-1)=Bc-2)
    (arithChart : let gr:=texEpochRecordGuidePos hg
      let G:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
      ∀ i<u,G.hi (c.tapeB (ALo+Int.ofNat i))=decide (i+1=u))
    (arithHigh : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bc-2)))))=true)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (shortBChart : ∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (center : Fin W.lanes→Nat) (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (guide : ∀ z,Bp≤z → z≤Bc-1 →
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (c.tapeB z)=
        if z=Bp ∨ z=Bc-1 then 1 else 0)
    (bSpan : Bp≤Bc-2)
    (header : ∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (shortAChart : ∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i+1=m))
    (tileChart : ∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (c.tapeA (Aj+Int.ofNat t))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0))
    (marked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
    (hm:m=1)
    (ownsA ownsB writeA : Int→Prop)
    (slot : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i))
    (arithLease : ∀ i<u,ownsB (ALo+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (homeLease : ∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (permitCode writeRecord writeHeader:Int→Prop)
    (rightLease:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → ownsB z)
    (code:permitCode (Bc-1))
    (recordB:∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (zeroGrant:writeHeader Bc) :
    let _view:=texOriginalDirectActualAFieldOrder
      (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp
    let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
    let R:=run C.stages (phaseSpliceOldCfg (11*W.lanes+1) (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 c)))
    let cut:=(u+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin W.lanes=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let total:=(List.ofFn bill).sum
    let out:=R (cut+total)
    let _exit:Fin (texActualR6LateStageCountMaterial W):=phaseSpliceNewMode 15 (Fin.last (11*W.lanes))
    let _gr:=texEpochRecordGuidePos hg
    let _pickHigh:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) w)))
    let seed:=phaseSpliceView (0:Fin 2) out
    let branchSeed:=phaseSpliceView (0:Fin 10) out
    let branchPaid:=((Bc-1)-seed.headB).toNat+1+1+11
    let z:=run C.zero branchSeed branchPaid
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (z.tapeB (Bc-1))=
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (c.tapeB (Bc-1)) := by
  intro view C R cut n bill total out exit gr pickHigh seed branchSeed branchPaid z
  let lowDecode:=fun (t : Fin 2 × Fin 2 × Fin 2 × Fin p ×
    Fin (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) =>
    rulerLowBit (unitRulerBits (unitRulerOld hN (unitRulerOld hw (unitRulerOld ha t.2.2.2.2))))
  let slotLow:=fun w=>lowDecode (texActualDonorProtectedMaterial hp hA w)
  let rightGuide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
  obtain ⟨early,hit,a0,b0,seedBKept,cols,endChart,choiceChart,slotChart,span,_,rightChart,_,_,stageVisits⟩ :=
    texActualSelectedLateStageBranchInputsEnlargedCurrentSlotMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E c entry
      Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right
      guide bSpan header shortAChart tileChart marked 0 (by change m=1; exact hm) (by intro i hi; omega) ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease
  have seedA : seed.headA=Aj := a0
  have seedB : seed.headB=Bp+Int.ofNat s := b0
  have recordA (i:Nat) (hi:i≤4) : ownsA (seed.headA+Int.ofNat i) := by
    rw [seedA]
    exact (slot i (by rw [hm]; omega)).1
  have lowNow (i:Nat) (hi:i≤4) : slotLow (seed.tapeA (seed.headA+Int.ofNat i))=decide (i=0) := by
    rw [seedA]
    exact slotChart i (by rw [hm]; omega)
  have endNow (i:Nat) (hi:i≤4) : stationarySlotPayload (by decide : 0<2) (seed.tapeA (seed.headA+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0) := by
    rw [seedA]
    have h : stationarySlotPayload (by decide : 0<2) (seed.tapeA (Aj+Int.ofNat i))=(if i=4*m then (1:Fin 2) else 0) :=
      endChart i (by rw [hm]; omega)
    have rhs : (if i=4*m then (1:Fin 2) else 0)=(if i=4 then (1:Fin 2) else 0) := by rw [hm]
    exact h.trans rhs
  have localBody:=texActualLateZeroTenCausalOpcodeOldBodyMaterial hp hA hd hh hr hg rightGuide seed rfl seed.headB Bc rfl span
    rightChart slotLow lowNow endNow ownsA ownsB permitCode writeRecord writeHeader recordA recordB
    (fun z lo hi=>rightLease z (by rwa [seedB] at lo) hi) code zeroGrant
  have rawBody:unitRulerOld hr (stationarySlotOld gr (z.tapeB (Bc-1)))=
      unitRulerOld hr (stationarySlotOld gr (seed.tapeB (Bc-1))):=localBody
  have seedTape:seed.tapeB=c.tapeB:=seedBKept
  have bodyEq:unitRulerOld hr (stationarySlotOld gr (z.tapeB (Bc-1)))=
      unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bc-1))):=by
    rw [seedTape] at rawBody
    exact rawBody
  have rawEq:texPreparedChildRawB hB hp hd hr (stationarySlotOld gr (z.tapeB (Bc-1)))=
      texPreparedChildRawB hB hp hd hr (stationarySlotOld gr (c.tapeB (Bc-1))):=by
    unfold texPreparedChildRawB
    rw [bodyEq]
  have secondEq:texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr (z.tapeB (Bc-1)))=
      texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr (c.tapeB (Bc-1))):=by
    unfold texFixedSecondBRead
    rw [rawEq]
  unfold texRefinedActualFullBpRead texFixedArithBRead
  rw [secondEq]

end TwoTapes.Physical.Preparation
