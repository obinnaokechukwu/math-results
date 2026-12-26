module
public import WindowTexActualLateZeroMeasuredPreRawPredicatesMaterial
public import WindowTexActualSelectedLateZeroMeasuredPreChildTokenMaterial
public import WindowTexActualSelectedLateZeroMeasuredPreEndpointHeadPairMaterial
public import WindowTexActualSelectedLateZeroMeasuredPreEndpointOpcodeMaterial
public import WindowTexActualSelectedLateZeroMeasuredPreEndpointHighMaterial
public import WindowTexActualSelectedLateZeroMeasuredPreEndpointBpGuideMaterial
public import WindowTexActualSelectedLateZeroMeasuredPreEndpointCopiedMaterial
public import WindowTexActualSelectedLateZeroMeasuredPreEndpointRecordLeftMaterial
public import WindowTexActualSelectedLateZeroMeasuredPreEndpointEndMarkMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

theorem texActualSelectedLateZeroMeasuredPreEndpointFieldsMaterial {q Q uu vv p a b g gamma ar : Nat}
    (W:TexActualR6CoreWidthsMaterial) (ha0:0<a)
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
    (before:Configuration Q (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (Aj Bp Bc ALo B0 : Int) (m s L K u : Nat)
    (mp : 0<m) (sp : 0<s) (up:0<u) (room : 8≤K)
    (atA : before.headA=Aj) (atB : before.headB=ALo)
    (layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m))
    (arithEnd : ALo+Int.ofNat (u-1)=Bc-2)
    (arithChart : let gr:=texEpochRecordGuidePos hg
      let G:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
      ∀ i<u,G.hi (before.tapeB (ALo+Int.ofNat i))=decide (i+1=u))
    (arithHigh : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB (Bc-2)))))=true)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (shortBChart : ∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (center : Fin W.lanes→Nat) (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (guide : ∀ z,Bp≤z → z≤Bc-1 →
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (before.tapeB z)=
        if z=Bp ∨ z=Bc-1 then 1 else 0)
    (bSpan : Bp≤Bc-2)
    (header : ∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (tileChart : ∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (before.tapeA (Aj+Int.ofNat t))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0))
    (marked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg)
        (before.tapeB ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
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
    (zeroGrant:writeHeader Bc)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (2*TexSelectedAllocatorFullA p a)→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)→Instruction (q+texActualR6CoreExtraMaterial W) (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (zero returned:Fin Q)
    (atMode4:before.state=lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩))
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠zero)
    (covered:let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
      ∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 2)) x y,
      let cm:=texActualR6CoreModeMaterial q W 2 loc
      let zz:=texActualR6RangeExtraIndexMaterial W 2 loc
      let row:=texActualR6LateRangeTwoDirectMaterial W C rest zz x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (C3:TexActualLateCodeThreeBanksMaterial W.lanes (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (F4:TexSlotCounterLens (TexEpochRecordGuideSize g*TexFixedArithFullB p b) ar)
    (loB4 hiB4 guide4:Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)→Bool)
    (low4 home4 stop4:Fin (2*TexSelectedAllocatorFullA p a)→Bool) (homeB4:Fin ar→Bool)
    (nonzero4:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 4),lift (texActualR6CoreModeMaterial q W 4 loc)≠zero)
    (covered4:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 4)) x y,
      let cm:=texActualR6CoreModeMaterial q W 4 loc
      let z:=texActualR6RangeExtraIndexMaterial W 4 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W kp C3 (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4 rest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (fit:u≤2*m)
    (arith4:∀ i<u,let w:=before.tapeB (ALo+Int.ofNat i); F4.lo w=decide (i=0) ∧ F4.hi w=decide (i+1=u))
    (short4:∀ i<m,let w:=before.tapeB (B0+Int.ofNat i); loB4 w=decide (i=0) ∧ hiB4 w=decide (i+1=m))
    (shortFactor4:∀ x y,F4.oldWord x=F4.oldWord y → loB4 x=loB4 y ∧ hiB4 x=hiB4 y)
    (launch:Fin uu) (workHigh:Fin (2*TexSelectedAllocatorFullA p a)→Bool)
    (workHighExact:∀ w,workHigh w=rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) w))))
    (unit:OriginalPaperPreWorkProgram 2 W.lanes (TexUnitMountedControl uu vv W.lanes gamma) (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (Fin gamma))
    (fixed:Fin vv) (source:CommandSchedule (OriginalPaperParallelAction W.lanes (Fin gamma))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin gamma))))
    (child:Configuration Q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (childEq:let middle:=run S before (u+(m+(m+m))+u)
      let c:=phaseSpliceView (0:Fin 2) middle
      let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
      child=run S middle (texActualLateZeroCompactOutcomeMaterial C c Bp Bc m s u center).1) :
    TexActualLateZeroPreContextGenericFieldsMaterial
      (child.headA=Aj) (child.headB=Bc)
      (@TexActualLateZeroRawOpcodeProp Q (2*TexSelectedAllocatorFullA p a) p b g hg child Bc)
      (texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) (child.tapeB Bc)=false)
      (@TexActualLateZeroRawHighProp Q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b) workHigh child Aj)
      (@TexActualLateZeroRawBpGuideProp Q (2*TexSelectedAllocatorFullA p a) p b g hg h0 hc hb hp hB hd hr before child Bc)
      (@TexActualLateZeroRawCopiedProp Q (2*TexSelectedAllocatorFullA p a) p b g gamma W.lanes hp hd hh hr hg E center s m Bp Bc before child)
      (@TexActualLateZeroRawRecordLeftProp Q (2*TexSelectedAllocatorFullA p a) p b g hg child Bc m)
      (@TexActualLateZeroRawEndMarkProp Q (2*TexSelectedAllocatorFullA p a) p b g hg hd hr child Bc m) := by
  have heads:= @texActualSelectedLateZeroMeasuredPreEndpointHeadPairMaterial q Q uu vv p a b g gamma ar W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E before Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right guide bSpan header tileChart marked hm ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease permitCode writeRecord writeHeader rightLease code recordB zeroGrant rest lift S zero returned atMode4 nonzero covered C3 F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4 nonzero4 covered4 fit arith4 short4 shortFactor4 launch workHigh workHighExact unit fixed source coins ordinal coin cursor latch child childEq
  refine ⟨heads.1,heads.2,?_,?_,?_,?_,?_,?_,?_⟩
  · exact @texActualSelectedLateZeroMeasuredPreEndpointOpcodeMaterial q Q uu vv p a b g gamma ar W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E before Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right guide bSpan header tileChart marked hm ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease permitCode writeRecord writeHeader rightLease code recordB zeroGrant rest lift S zero returned atMode4 nonzero covered C3 F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4 nonzero4 covered4 fit arith4 short4 shortFactor4 launch workHigh workHighExact unit fixed source coins ordinal coin cursor latch child childEq
  · exact @texActualSelectedLateZeroMeasuredPreChildTokenMaterial q Q uu vv p a b g gamma ar W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E before Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right guide bSpan header tileChart marked hm ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease permitCode writeRecord writeHeader rightLease code recordB zeroGrant rest lift S zero returned atMode4 nonzero covered C3 F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4 nonzero4 covered4 fit arith4 short4 shortFactor4 launch workHigh workHighExact unit fixed source coins ordinal coin cursor latch child childEq
  · exact @texActualSelectedLateZeroMeasuredPreEndpointHighMaterial q Q uu vv p a b g gamma ar W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E before Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right guide bSpan header tileChart marked hm ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease permitCode writeRecord writeHeader rightLease code recordB zeroGrant rest lift S zero returned atMode4 nonzero covered C3 F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4 nonzero4 covered4 fit arith4 short4 shortFactor4 launch workHigh workHighExact unit fixed source coins ordinal coin cursor latch child childEq
  · exact @texActualSelectedLateZeroMeasuredPreEndpointBpGuideMaterial q Q uu vv p a b g gamma ar W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E before Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right guide bSpan header tileChart marked hm ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease permitCode writeRecord writeHeader rightLease code recordB zeroGrant rest lift S zero returned atMode4 nonzero covered C3 F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4 nonzero4 covered4 fit arith4 short4 shortFactor4 launch workHigh workHighExact unit fixed source coins ordinal coin cursor latch child childEq
  · exact @texActualSelectedLateZeroMeasuredPreEndpointCopiedMaterial q Q uu vv p a b g gamma ar W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E before Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right guide bSpan header tileChart marked hm ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease permitCode writeRecord writeHeader rightLease code recordB zeroGrant rest lift S zero returned atMode4 nonzero covered C3 F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4 nonzero4 covered4 fit arith4 short4 shortFactor4 launch workHigh workHighExact unit fixed source coins ordinal coin cursor latch child childEq
  · exact @texActualSelectedLateZeroMeasuredPreEndpointRecordLeftMaterial q Q uu vv p a b g gamma ar W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E before Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right guide bSpan header tileChart marked hm ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease permitCode writeRecord writeHeader rightLease code recordB zeroGrant rest lift S zero returned atMode4 nonzero covered C3 F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4 nonzero4 covered4 fit arith4 short4 shortFactor4 launch workHigh workHighExact unit fixed source coins ordinal coin cursor latch child childEq
  · exact @texActualSelectedLateZeroMeasuredPreEndpointEndMarkMaterial q Q uu vv p a b g gamma ar W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E before Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right guide bSpan header tileChart marked hm ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease permitCode writeRecord writeHeader rightLease code recordB zeroGrant rest lift S zero returned atMode4 nonzero covered C3 F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4 nonzero4 covered4 fit arith4 short4 shortFactor4 launch workHigh workHighExact unit fixed source coins ordinal coin cursor latch child childEq

end TwoTapes.Physical.Preparation
