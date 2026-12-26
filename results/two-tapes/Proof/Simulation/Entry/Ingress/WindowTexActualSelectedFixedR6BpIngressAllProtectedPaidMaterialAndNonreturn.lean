module
public import WindowTexActualFirstStartupSentinelModesNeverReturnedMaterial
public import WindowTexActualSelectedFixedR6BpIngressProtectedPaidMaterial
public import WindowTexActualBpWholeIngressAEchoRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual globally mounted Bp run preserves its full A tape
and the genuine independent protected B observation at every paid
prefix. This is not inferred from final A equality: each local
actual Bp row echoes A, and the already measured same-P mount
transports its literal prefix. The genuine final stationary route
has the already measured A endpoint. -/
theorem texActualSelectedFixedR6BpIngressAllProtectedPaidMaterialAndNonreturn
    {q a rA p b h k g opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hrA : 0<rA)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hB : 0<TexFixedArithRaw b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg : 0<h)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (enc : Fin p≃(Fin k → Fin g×Bool))
    (old : Table q (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (full : Table W.startupModes (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (allocatorStop : Fin W.startupModes)
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W) → Fin (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) →
      Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)) →
      Instruction (q+texActualR6CoreExtraMaterial W) (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
        (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (blank : Fin g) (blankWord : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (ordinal coin cursor L m s : Nat) (mp : 0<m) (fit : m≤L) (positive : 0<s) (sFit : s≤L)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (Bp Bc : Int)
    (c : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (ownsA ownsB writeGuide : Int → Prop)
    (layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m))
    (atCorner : c.headB=Bc-1)
    (leaseA : ∀ i<L,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ z,Bp≤z → z≤Bc-1 → ownsB z ∧ writeGuide z) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    let D:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hrA
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hrA
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
    let longLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let longHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let shortLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let shortHi:=high
    let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr W.blocks longLo longHi shortLo shortHi
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hrA hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let bw:=2+(4*(W.blocks+2)+16)+3
    let bmode:=fun i : Fin bw=>lift (texActualR6CoreModeMaterial q W 0 (texActualR6StartupBpLocalModeMaterial W i))
    let hmode:=lift (texActualR6CoreModeMaterial q W 0 (texActualR6StartupRightCornerLocalModeMaterial W 2))
    let terminal:=phaseSpliceNewMode (2+(4*(W.blocks+2)+16)) (2:Fin 3)
    let next:=lift (texActualR6CoreModeMaterial q W 14 ingressEntry)
    let cfg:=fun x : Configuration bw A D=>(⟨bmode x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration Q A D)
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let seed2 : Configuration 2 A D:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let seed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (4*(W.blocks+2)+16) seed2)
    let BR:=run B seed
    let R:=run S c
    let paid:=1+((W.blocks+2)*(m+m)+4*(L+L))+(s+1)
    let out:=R (paid+1)
    let guideRead:=texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr
    let observe:=texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    c.state=hmode →
    (∀ i<L,let w:=c.tapeA (c.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L)) →
    (∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m)) →
    (∀ i<s,(texChildHeaderPackedWriter hd).first
      (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i))))=decide (i=0)) →
    (∀ t≤paid+1,(R t).tapeA=c.tapeA) ∧
    (∀ t≤paid+1,∀ z,observe ((R t).tapeB z)=observe (c.tapeB z)) ∧
    out.tapeB=(R paid).tapeB ∧
    0<paid ∧ paid≤(2*(W.blocks+2)+11)*L ∧
    (∀ t≤paid,0<t → R t=cfg (BR t)) ∧
    (R paid).state=bmode terminal ∧ out.state=next ∧
    out.headA=c.headA ∧ out.headB=Bp ∧ out.tapeA=c.tapeA ∧
    (∀ z,Bp≤z → z≤Bc-1 → guideRead (out.tapeB z)=(if z=Bp ∨ z=Bc-1 then 1 else 0)) ∧
    (∀ z,stationarySlotPayload gr (out.tapeB z)=stationarySlotPayload gr (c.tapeB z)) ∧
    (∀ z,z<Bp ∨ Bc-1<z → out.tapeB z=c.tapeB z) ∧
    (∀ t≤paid+1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid+1,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) ∧
    (∀ t≤paid+1,(R t).state≠returned) := by
  intro E A D Q home low high oldA gr highB H longLo longHi shortLo shortHi B raw base U V read token put unit launch core lift
    bw bmode hmode terminal next cfg zero returned code prod live done S P seed2 seed BR R paid out guideRead observe wrap
    atMode long short header
  have measured:=texActualSelectedFixedR6BpIngressProtectedPaidMaterial W ha0 hN hw ha hA hrA h0 hc hb hB hp hd hh hr hg
    hinner enc old full allocatorStop ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord
    source coins ordinal coin cursor L m s mp fit positive sFit latch Bp Bc c ownsA ownsB writeGuide layout
    atCorner leaseA leaseB atMode long short header
  have mounted : ∀ t≤paid,0<t → R t=cfg (BR t) := measured.2.2.2.2.1
  have echoRows : ∀ i x y,(B i x y).writeA=x :=
    texActualBpWholeIngressAEchoRowsMaterial (a:=A) (b:=b) (p:=p) (g:=h)
      hg h0 hc hb hp hB hd hr W.blocks longLo longHi shortLo shortHi
  have localA : ∀ t,(BR t).tapeA=c.tapeA := by
    intro t
    have echo:=texActualBpWriteAEchoEveryRunPrefixMaterial (q:=bw) (a:=A) (b:=D) B seed echoRows t
    change (BR t).tapeA=seed.tapeA at echo
    exact echo
  have finalA : out.tapeA=c.tapeA := by
    obtain ⟨_obs,_echo,_pos,_cost,_mount,_ready,_mode,_atA,_atB,endA,_rest⟩:=measured
    exact endA
  have allA : ∀ t≤paid+1,(R t).tapeA=c.tapeA := by
    intro t ht
    by_cases inside:t≤paid
    · by_cases zero:t=0
      · subst t
        rfl
      · have eq : (R t).tapeA=(BR t).tapeA :=
          congrArg Configuration.tapeA (mounted t inside (Nat.pos_of_ne_zero zero))
        exact eq.trans (localA t)
    · have date:t=paid+1 := by omega
      rw [date]
      exact finalA
  have finalMode:out.state=next:=by
    obtain ⟨_,_,_,_,_,_,h,_,_,_,_,_,_,_,_⟩:=measured
    exact h
  have nonreturn : ∀t≤paid+1,(R t).state≠returned:=by
    intro t ht
    by_cases inside:t≤paid
    · by_cases h:t=0
      · subst t
        change c.state≠returned
        rw [atMode]
        exact (texActualFirstStartupSentinelModesNeverReturnedMaterial q opening closing W allocatorStop).2.1
          (texActualR6StartupRightCornerLocalModeMaterial W 2)
      · rw [mounted t inside (Nat.pos_of_ne_zero h)]
        exact (texActualFirstStartupSentinelModesNeverReturnedMaterial q opening closing W allocatorStop).2.1
          (texActualR6StartupBpLocalModeMaterial W (BR t).state)
    · have date:t=paid+1:=by omega
      rw [date]
      change out.state≠returned
      rw [finalMode]
      intro eq
      have h:=texActualEpochSentinelOldModeInjectiveMaterial opening closing eq
      exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 14 (by decide) ingressEntry).2.1 h
  refine ⟨allA,?_⟩
  obtain ⟨obs,echo,pos,bound,actual,ready,mode,atA,atB,tapeA,tags,outer,exterior,visits,work⟩:=measured
  exact ⟨obs,echo,pos,bound,actual,ready,mode,atA,atB,tapeA,tags,outer,exterior,visits,work,nonreturn⟩

end TwoTapes.Physical.Preparation
