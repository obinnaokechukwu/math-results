module
public import WindowTexActualSelectedFixedR6StrictChildCallerMaterial
public import WindowTexActualFirstReturnSelectedResetMeasuredMaterial
public import WindowTexActualR6EpochSentinelFirstResetQuietWorkMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual concrete selected R6 reset after the strict caller has
reached its real code1 resume. The fixed first-reset direct overlay,
physical U/V/E and unit bank are the same literal P factory as
the native strict child caller. All physical facts follow from
the measured selected reset on that actual reached configuration. -/
theorem texActualSelectedFixedR6FirstResetFromActualResumeMaterialAndNonreturn
    {q a rA p b h k g opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hrA : 0<rA)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hB : 0<TexFixedArithRaw b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg : 0<h)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (enc : Fin p≃(Fin k→Fin g×Bool))
    (old : Table q (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (full : Table W.startupModes (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (allocatorStop : Fin W.startupModes)
    (H : Table 3 (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (rest suffix : Fin (texActualR6CoreExtraMaterial W)→Fin (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))→
      Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b))→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
        (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (next : Fin (texActualR6CoreRangeWidthMaterial W 6)) (movingEntry : Fin W.movingCopy)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (blank : Fin g) (blankWord : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (ctrl : Fin 1) (ordinal coin cursor : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (B0 : Int) (m : Nat) (mPos : 0<m) (kPos : 0<W.slotFactor)
    (ownsA ownsB navA : Int→Prop) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hrA
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hrA
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let D:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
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
    let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=rA) (a:=a) ha0 hN hw ha hA hrA
    let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=p) (b:=b) (g:=h) hb hp hB hd hr hg
    let loB:=fun w : Fin D=>rulerLowBit (bBits w)
    let hiB:=fun w : Fin D=>rulerHighBit (bBits w)
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=rA) (a:=a) hN hw ha hA hrA
    let lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0 (texActualFirstReturnSelectedANavWordMaterial (r:=rA) (a:=a) hN hw ha hA hrA w)
    let edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA rA a) (by decide) w
    let keep:=fun w : Fin A=>texSelectedAllocatorProtectedA (r:=rA) (a:=a) ha0 hN hw ha hA hrA (stationarySlotOld (h:=TexSelectedAllocatorFullA rA a) (by decide : 0<2) w)
    let deep:=fun w : Fin A=>texSelectedStartupDeepA (r:=rA) (a:=a) ha0 hN hw ha hA hrA (stationarySlotOld (h:=TexSelectedAllocatorFullA rA a) (by decide : 0<2) w)
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let direct:=texActualR6FirstResetDirectMaterial W resetPut loB hiB lowA next rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    ∀ (resumed : Configuration Q A D),
    resumed.state=lift (texActualR6FirstResetModeMaterial q W 0) →
    resumed.headB=B0+Int.ofNat (m+1) →
    (∀ i≤2,ownsB (resumed.headB-Int.ofNat i)) →
    (∀ i<W.slotFactor*m,ownsA (resumed.headA+Int.ofNat i) ∧ navA (resumed.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i)) →
    (∀ i<m,loB (resumed.tapeB (B0+Int.ofNat i))=decide (i=0) ∧
      hiB (resumed.tapeB (B0+Int.ofNat i))=decide (i+1=m)) →
    let offset:=if W.slotFactor%2=0 then m-1 else 0
    let resetPaid:=2+W.slotFactor*m+(W.slotFactor*m+(m-offset)+2)
    let Run:=run S resumed
    let out:=Run resetPaid
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x ctrl ordinal coin cursor latch
    (∀ t<resetPaid,(Run t).state≠lift (texActualR6CoreModeMaterial q W 6 next)) ∧
    out.state=lift (texActualR6CoreModeMaterial q W 6 next) ∧
    out.headA=resumed.headA ∧ out.headB=resumed.headB ∧
    (∀ t≤resetPaid,(Run t).tapeB=resumed.tapeB ∧ ownsA (Run t).headA ∧ ownsB (Run t).headB) ∧
    (∀ t≤resetPaid,∀ z,keep ((Run t).tapeA z)=keep (resumed.tapeA z) ∧ deep ((Run t).tapeA z)=deep (resumed.tapeA z)) ∧
    (∀ i<W.slotFactor*m,let w:=out.tapeA (resumed.headA+Int.ofNat i)
      lowA w=decide (i=0) ∧ highA w=decide (i+1=W.slotFactor*m) ∧
      originA w=decide (i=0) ∧ edgeA w=(if i+1=W.slotFactor*m then 1 else 0)) ∧
    (∀ z,(∀ i<W.slotFactor*m,z≠resumed.headA+Int.ofNat i) → out.tapeA z=resumed.tapeA z) ∧
    resetPaid≤(2*W.slotFactor+5)*m ∧
    (∀ t≤resetPaid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap resumed)=
      some (wrap (Run t),texTwoTapeOriginalQuietReports Run cursor ordinal 0 t)) ∧
    (∀t≤resetPaid,(Run t).state≠returned) := by
  intro E A home low high D Q oldA gr raw base U V read token put unit launch resetPut bBits loB hiB aBits lowA highA originA edgeA keep deep repaintStart direct core lift returned zero code prod live done S P resumed state poseB approach leaseA leaseB ruler offset resetPaid Run out wrap
  let c : Configuration 3 A D:=phaseSpliceView 0 resumed
  obtain ⟨early,hit,headA,headB,visits,held,chart,exterior,bound⟩:=
    texActualFirstReturnSelectedResetMeasuredMaterial ha0 hN hw ha hA hrA hb hp hB hd hr hg c rfl W.slotFactor m kPos mPos
      B0 poseB ownsA ownsB navA approach leaseA leaseB ruler
  let bank:=texActualFirstReturnResetBankMaterial W.slotFactor resetPut loB hiB lowA
  let seed:=phaseSpliceOldCfg 7 (phaseSpliceOldCfg (W.slotFactor+1) c)
  let R:=run bank seed
  have pos : 0<resetPaid := by dsimp [resetPaid]; omega
  have native:=texActualR6EpochSentinelFirstResetPaidMaterial W gr hd hr old full allocatorStop oldA H B
    ingressEntry resetPut loB hiB lowA next rest suffix movingEntry token T rootEntry home low seed resetPaid pos early hit
  have seedEq : (⟨lift (texActualR6FirstResetModeMaterial q W seed.state),seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩ : Configuration Q A D)=resumed := by
    have parts : resumed=⟨resumed.state,resumed.tapeA,resumed.tapeB,resumed.headA,resumed.headB⟩ := by cases resumed; rfl
    rw [parts]
    change (⟨lift (texActualR6FirstResetModeMaterial q W 0),resumed.tapeA,resumed.tapeB,resumed.headA,resumed.headB⟩ : Configuration Q A D)=_
    rw [state]
  have same (t : Nat) (ht : t≤resetPaid) :
      Run t=⟨lift (texActualR6FirstResetOutputMaterial q W next (R t).state),
        (R t).tapeA,(R t).tapeB,(R t).headA,(R t).headB⟩ := by
    have h:=native.1 t ht
    change run S (⟨lift (texActualR6FirstResetModeMaterial q W seed.state),seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩ : Configuration Q A D) t=_ at h
    rw [seedEq] at h
    exact h
  have beforeZero : ∀ t<resetPaid,(Run t).state≠zero := by
    intro t ht
    have h:=native.2.1 t ht
    change (run S (⟨lift (texActualR6FirstResetModeMaterial q W seed.state),seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩ : Configuration Q A D) t).state≠zero at h
    rw [seedEq] at h
    exact h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,bound,?_,?_⟩
  · intro t ht
    have h:=native.2.2.1 t ht
    change (run S (⟨lift (texActualR6FirstResetModeMaterial q W seed.state),seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩ : Configuration Q A D) t).state≠lift (texActualR6CoreModeMaterial q W 6 next) at h
    rw [seedEq] at h
    exact h
  · have h:=native.2.2.2
    change (run S (⟨lift (texActualR6FirstResetModeMaterial q W seed.state),seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩ : Configuration Q A D) resetPaid).state=_ at h
    rw [seedEq] at h
    exact h
  · exact (congrArg Configuration.headA (same resetPaid (Nat.le_refl _))).trans headA
  · exact (congrArg Configuration.headB (same resetPaid (Nat.le_refl _))).trans headB
  · intro t ht
    rw [same t ht]
    exact visits t ht
  · intro t ht z
    rw [same t ht]
    exact held t ht z
  · intro i hi
    have eq : out.tapeA=(R resetPaid).tapeA := congrArg Configuration.tapeA (same resetPaid (Nat.le_refl _))
    change lowA (out.tapeA (resumed.headA+Int.ofNat i))=_ ∧
      highA (out.tapeA (resumed.headA+Int.ofNat i))=_ ∧
      originA (out.tapeA (resumed.headA+Int.ofNat i))=_ ∧ edgeA (out.tapeA (resumed.headA+Int.ofNat i))=_
    rw [eq]
    exact chart i hi
  · intro z off
    have eq : out.tapeA=(R resetPaid).tapeA := congrArg Configuration.tapeA (same resetPaid (Nat.le_refl _))
    rw [eq]
    exact exterior z off
  · exact texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit ctrl resumed source coins
      ordinal coin cursor resetPaid latch beforeZero
  · intro t ht
    rw [same t ht]
    intro bad
    have eq:=texActualEpochSentinelOldModeInjectiveMaterial opening closing bad
    change texActualR6FirstResetOutputMaterial q W next (R t).state=texActualR6ReturnedModeMaterial q W at eq
    unfold texActualR6FirstResetOutputMaterial at eq
    split at eq
    · exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 6 (by decide) next).2.1 eq
    · exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 5 (by decide)
        (texActualR6FirstResetEmbedIndexMaterial W (R t).state)).2.1 eq

end TwoTapes.Physical.Preparation
