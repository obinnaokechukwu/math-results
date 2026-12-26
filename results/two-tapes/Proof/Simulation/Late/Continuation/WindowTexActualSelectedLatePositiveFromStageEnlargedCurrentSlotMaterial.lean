module
public import WindowTexActualSelectedLateStageBranchInputsEnlargedCurrentSlotMaterial
public import WindowTexActualLatePositiveThirtyTwoNamedMeasuredMaterial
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
theorem texActualSelectedLatePositiveFromStageEnlargedCurrentSlotMaterial {p a b g gamma : Nat}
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
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (pos:0<e) (permitCode grantChild writeRecord:Int→Prop)
    (parentShelfLease:∀ i<e,ownsB (Bp+Int.ofNat i))
    (donorCorridor:∀ z,Bp≤z → z≤Bp+Int.ofNat s → ownsB z)
    (rightLease:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → ownsB z)
    (code:permitCode (Bc-1))
    (childRead:∀ i≤e,ownsB (Bc+Int.ofNat i))
    (childWrite:∀ i<e,grantChild (Bc+Int.ofNat i))
    (recordB:∀ i≤4*m,ownsB (Bc+Int.ofNat e+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat e+Int.ofNat i))
    (backLease:∀ i≤e,ownsB ((Bc+Int.ofNat e)-Int.ofNat i)) :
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
    let gr:=texEpochRecordGuidePos hg
    let pickHigh:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) w)))
    let seed:=phaseSpliceView (0:Fin 2) out
    let branchSeed:=phaseSpliceView (0:Fin 32) out
    let pTime:=(s+1)+(e+(e+e))+s
    let aTime:=((Bc-1)-seed.headB).toNat+1+1
    let branchPaid:=pTime+aTime+(e+(e+e)+e)+(n+(n+n+(e+e)))
    let z:=run C.positive branchSeed branchPaid
    (∀ t<cut+total,(R t).state.val≠15+11*W.lanes) ∧
    out.state.val=15+11*W.lanes ∧
    (∀ t≤cut+total,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<2^e,pickHigh (out.tapeA (out.headA+Int.ofNat i))=decide (i+1=2^e)) ∧
    (∀ t<branchPaid,(run C.positive branchSeed t).state≠31) ∧ z.state=31 ∧
    (∀ t≤branchPaid,ownsA (run C.positive branchSeed t).headA ∧ ownsB (run C.positive branchSeed t).headB) ∧
    z.headA=Aj ∧ z.headB=Bc ∧
    unitRulerBits (stationarySlotOld gr (z.tapeB (Bc-1)))=texLateDirectReturnCode ∧
    (∀ i<e,let w:=unitRulerOld hr (stationarySlotOld gr (z.tapeB (Bc+Int.ofNat i)))
      (texChildHeaderPackedWriter hd).token w=true ∧ (texChildHeaderPackedWriter hd).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hd).last w=decide (i+1=e)) ∧
    (∀ l i,i≤4*m → E (stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (z.tapeB (Bc+Int.ofNat e+Int.ofNat i)))))) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l) ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg (z.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
    ∀ i≤4*m,stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (z.tapeB (Bc+Int.ofNat e+Int.ofNat i))))))=(if i=4*m then (1:Fin 2) else 0) := by
  intro view C R cut n bill total out exit gr pickHigh seed branchSeed pTime aTime branchPaid z
  let lowDecode:=fun (t : Fin 2 × Fin 2 × Fin 2 × Fin p ×
    Fin (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) =>
    rulerLowBit (unitRulerBits (unitRulerOld hN (unitRulerOld hw (unitRulerOld ha t.2.2.2.2))))
  let home:=fun w:Fin (TexFixedArithFullB p b)=>
    decide (stationarySlotPayload (by decide : 0<2)
      (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hd hr w))=(1:Fin 2))
  let outerHome:=fun w=>home (stationarySlotOld gr w)
  let headerLast:=fun w=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr w))
  let rightGuide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
  let shelf:=fun w=>texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr w)
  obtain ⟨early,hit,a0,b0,_,cols,endChart,choiceChart,slotChart,span,homeChart,rightChart,headerNow,correctedNow,stageVisits⟩ :=
    texActualSelectedLateStageBranchInputsEnlargedCurrentSlotMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E c entry
      Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right
      guide bSpan header shortAChart tileChart marked e mScale corrected ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease
  have pow : ∀ j:Nat,j≤2^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; have q:=Nat.two_pow_pos j; omega
  have eCap:e≤m := by rw [mScale]; exact pow e
  have seedA : seed.headA=Aj := a0
  have seedB : seed.headB=Bp+Int.ofNat s := b0
  have park : ownsA seed.headA := by
    rw [seedA]
    have own:ownsA (Aj+Int.ofNat 0):=(slot 0 (Nat.zero_le _)).1
    change ownsA (Aj+0) at own
    rw [Int.add_zero] at own
    exact own
  have grantA (i:Nat) (hi:i<e) : ownsA (seed.headA+Int.ofNat i) ∧ writeA (seed.headA+Int.ofNat i) := by
    rw [seedA]
    exact slot i (by omega)
  have recordA (i:Nat) (hi:i≤4*m) : ownsA (seed.headA+Int.ofNat i) := by rw [seedA]; exact (slot i hi).1
  have lowNow (i:Nat) (hi:i≤4*m) : lowDecode (texActualDonorProtectedMaterial hp hA (seed.tapeA (seed.headA+Int.ofNat i)))=decide (i=0) := by
    rw [seedA]; exact slotChart i hi
  have endNow (i:Nat) (hi:i≤4*m) : stationarySlotPayload (by decide : 0<2) (seed.tapeA (seed.headA+Int.ofNat i))=(if i=4*m then (1:Fin 2) else 0) := by
    rw [seedA]; exact endChart i hi
  obtain ⟨localFirst,localHit,localA,localB,opcode,headers,recordData,recordLeft,recordEnd,_,localVisits⟩ :=
    texActualLatePositiveThirtyTwoNamedMeasuredMaterial hp hA hd hh hr hg outerHome
      (fun w=>unaryShortShelfActive hb (shelf w)) (fun w=>unaryShortShelfFirst (shelf w)) (fun w=>unaryShortShelfLast (shelf w))
      headerLast rightGuide seed rfl Bp Bc s e sp pos seedB span homeChart correctedNow headerNow rightChart
      ownsA ownsB writeA permitCode grantChild park grantA parentShelfLease
      (fun z lo hi=>donorCorridor z lo (by rwa [seedB] at hi)) readLease
      (fun z lo hi=>rightLease z (by rwa [seedB] at lo) hi) code childRead childWrite m lowDecode lowNow endNow writeRecord recordA recordB backLease
  have stageEarly (t:Nat)(ht:t<cut+total):(R t).state.val≠15+11*W.lanes := by
    intro eq
    apply early t ht
    apply Fin.ext
    exact eq
  have stageHit : out.state.val=15+11*W.lanes := congrArg Fin.val hit
  have choice (i:Nat) (hi:i<2^e) : pickHigh (out.tapeA (out.headA+Int.ofNat i))=decide (i+1=2^e) := by
    rw [a0]; exact choiceChart i hi
  refine ⟨stageEarly,stageHit,stageVisits,choice,localFirst,localHit,localVisits,localA.trans seedA,localB,opcode,headers,?_,recordLeft,recordEnd⟩
  intro l i hi
  have h := recordData i hi
  rw [seedA] at h
  exact (congrArg (fun d=>E d l) h).trans (cols l i (by omega))

end TwoTapes.Physical.Preparation
