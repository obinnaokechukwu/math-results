module
public import WindowTexActualSelectedLateStageMeasuredFromRawLowTileChartsEnlargedCurrentSlotMaterial
public import WindowTexActualSelectedCleanStageBranchReadbackCurrentSlotMaterial
import Lean.Elab.Tactic.Omega

/- Current physical slot only: original native body consumes only local slot zero
relative to the attained Aj, not an artificial new full 2^u allocation. -/
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual subsequent stationary child staging, no first-direct
mirror seek. The initial physical B pose is the reached arithmetic
low from the real next-slot short author. Original 15+11n+1 modes;
all required readers follow from the actual raw input charts. -/
theorem texActualSelectedLateStageBranchInputsEnlargedCurrentSlotMaterial {p a b g gamma : Nat}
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
    (e:Nat) (mScale:m=2^e)
    (corrected : ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e))
    (ownsA ownsB writeA : Int→Prop)
    (slot : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i))
    (arithLease : ∀ i<u,ownsB (ALo+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (homeLease : ∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i)) :
    let view:=texOriginalDirectActualAFieldOrder
      (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp
    let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
    let R:=run C.stages (phaseSpliceOldCfg (11*W.lanes+1) (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 c)))
    let cut:=(u+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin W.lanes=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let total:=(List.ofFn bill).sum
    let out:=R (cut+total)
    let exit:Fin (texActualR6LateStageCountMaterial W):=phaseSpliceNewMode 15 (Fin.last (11*W.lanes))
    let gr:=texEpochRecordGuidePos hg
    let pickHigh:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) w)))
    let lowDecode:=fun (t : Fin 2 × Fin 2 × Fin 2 × Fin p ×
      Fin (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) =>
      rulerLowBit (unitRulerBits (unitRulerOld hN (unitRulerOld hw (unitRulerOld ha t.2.2.2.2))))
    let slotLow:=fun w=>lowDecode (texActualDonorProtectedMaterial hp hA w)
    let home:=fun w:Fin (TexFixedArithFullB p b)=>
      decide (stationarySlotPayload (by decide : 0<2)
        (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hd hr w))=(1:Fin 2))
    let outerHome:=fun w=>home (stationarySlotOld gr w)
    let headerLast:=fun w=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr w))
    let rightGuide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let shelf:=fun w=>texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr w)
    (∀ t<cut+total,(R t).state≠exit) ∧
    out.state=exit ∧ out.headA=Aj ∧ out.headB=Bp+Int.ofNat s ∧ out.tapeB=c.tapeB ∧
    (∀ j i,i<n → E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld
      (view (out.tapeA (Aj+Int.ofNat i))))) j=
      texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld gr (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center j-2*m+i)))) j) ∧
    (∀ i≤4*m,stationarySlotPayload (by decide : 0<2) (out.tapeA (Aj+Int.ofNat i))=(if i=4*m then 1 else 0)) ∧
    (∀ i<2^e,pickHigh (out.tapeA (Aj+Int.ofNat i))=decide (i+1=2^e)) ∧
    (∀ i≤4*m,slotLow (out.tapeA (Aj+Int.ofNat i))=decide (i=0)) ∧
    out.headB≤Bc-1 ∧
    (∀ z,Bp≤z → z≤out.headB → outerHome (out.tapeB z)=decide (z=Bp)) ∧
    (∀ z,out.headB≤z → z≤Bc-1 → rightGuide (out.tapeB z)=decide (z=Bc-1)) ∧
    (∀ i<s,headerLast (out.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) ∧
    (∀ i<e,let w:=shelf (out.tapeB (Bp+Int.ofNat i));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) ∧
    ∀ t≤cut+total,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro view C R cut n bill total out exit gr pickHigh lowDecode slotLow home outerHome headerLast rightGuide shelf
  obtain ⟨early,hit,a0,b0',heldB,cols,heldA,endChart,visits⟩ :=
    texActualSelectedLateStageMeasuredFromRawLowTileChartsEnlargedCurrentSlotMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E c entry
      Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right
      guide bSpan header shortAChart tileChart marked ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease
  have rawB : ∀ z,stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr (c.tapeB z) := by intro z; rw [heldB]
  have oldShort (i:Nat) (hi:i<m) :
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
        (stationarySlotOld (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i)))))=decide (i+1=m) := (shortAChart i hi).2
  obtain ⟨choice,slotNow,guideNow,headerNow,shelfNow⟩ :=
    texActualSelectedCleanStageBranchReadbackCurrentSlotMaterial hp hN hw ha hA h0 hc hb hB hd hr hg c.tapeA out.tapeA c.tapeB out.tapeB
      Aj Bp Bc K m u e s room mp heldA rawB oldShort tileChart guide header corrected
  obtain ⟨homeCorridor,_⟩ := texActualSelectedBpHomeChartsMaterial hg h0 hc hb hp hB hd hr c.tapeB Bp Bc W.blocks L m s mp layout guide
  have span2 : out.headB≤Bc-2 := by
    have extent : 2≤(W.blocks+2)*m := by
      have h:W.blocks+2≤(W.blocks+2)*m := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (W.blocks+2) (Nat.succ_le_of_lt mp)
      omega
    have extent2 : 2≤4*L+1+(W.blocks+2)*m := by omega
    have cast : Int.ofNat 2≤Int.ofNat (4*L+1+(W.blocks+2)*m) := Int.ofNat_le.mpr extent2
    change (2:Int)≤Int.ofNat (4*L+1+(W.blocks+2)*m) at cast
    calc
      out.headB = Bp+Int.ofNat s := b0'
      _ ≤ Bp+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m)-2 := by omega
      _ = Bc-2 := by rw [layout]
  refine ⟨early,hit,a0,b0',heldB,cols,?_,?_,slotNow,Int.le_trans span2 (by omega),?_,?_,headerNow,shelfNow,visits⟩
  · intro i hi
    have h : stationarySlotPayload (by decide : 0<2) (out.tapeA (Aj+Int.ofNat i))=
        (if i+1=4*m+1 then 1 else 0) := endChart i (by omega)
    by_cases edge:i=4*m
    · rw [ite_eq_left edge]
      exact h.trans (ite_eq_left (congrArg (fun z=>z+1) edge))
    · have ne : i+1≠4*m+1 := by omega
      rw [ite_eq_right edge]
      exact h.trans (ite_eq_right ne)
  · intro i hi
    rw [←mScale] at hi ⊢
    exact choice i hi
  · intro z lo hi
    change home (stationarySlotOld gr (out.tapeB z))=_
    rw [heldB]
    exact homeCorridor z lo (hi.trans span2)
  · intro z lo hi
    have bpBefore : Bp<out.headB := by rw [b0']; have pos : 0<Int.ofNat s:=Int.ofNat_lt.mpr sp; omega
    have notHome : z≠Bp := by omega
    change decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (out.tapeB z)=1)=_
    rw [guideNow z (by omega) hi]
    by_cases right:z=Bc-1
    · simp [right]
    · simp [right,notHome]

end TwoTapes.Physical.Preparation
