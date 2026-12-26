module
public import WindowTexActualMovingAttainedPreChildPacketMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreMovingChildCallerFromReceiptMaterial
public import WindowTexActualMovingReturnRawInletFromStrictExteriorMaterial
public import WindowTexActualMovingReturnChildHeaderAndColumnsMaterial
public import WindowTexActualMovingEarnedCallerPacketMaterial
public import WindowTexActualMovingPhysicalInputMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual moving slot, using the genuine local inlet and
one actual smaller enriched I4; the same chosen child's code2
two-row caller is followed by the actual fixed moving return.
The receipt keeps actual causal work/event/tree, original
physical prefix observations and the actual detector/last stage.
No independently selected future state. -/
theorem texActualSelectedEnlargedCompleteCoreAnyMovingEarnedPhysicalFromPacketMaterial {q a b p h g k K opening closing:Nat}{OA:Type}
    (hg:0<h) (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (D:(Fin (k+1)→Bool)≃Fin h) (enc:Fin p≃(Fin k→Fin g×Bool)) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart price row parentOrdinal coin parentCursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (s jSlot:Nat) (positive:0<s) (Kroom:8≤K) (_liveSlot:jSlot<2^texShortScale s) (A1 Bp:Int)
    (parentLogical logical:TexActualVirtualRecordMaterial k g) (head:Fin k→Nat) (center:Fin k→Int) (sign:Fin k→Bool) (used:Fin k→Nat)
    (ordinary:Bool)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA)
    (ownsA ownsB writesA writesB:Int→Prop) :
    let blocks:=k+10
    let allLanes:=k*(315+2*k)+10
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let A:=2*TexSelectedAllocatorFullA p a
    let BSize:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1
    ∀ (old:Table q A BSize)
      (baseRest:Fin (texActualR6CoreExtraMaterial W)→Fin A→Fin BSize→Instruction (q+texActualR6CoreExtraMaterial W) A BSize)
      (T:TexActualEpochGlobalPhaseTablesMaterial A BSize opening closing)
      (rootEntry:Fin (q+texActualR6CoreExtraMaterial W)) (blank:Fin g) (blankWord:Fin BSize)
      (parent x:Configuration Q A BSize),
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k (texOriginalActualMovingFullReturnCount K k+20)
      (texActualDetectorAllFitCount k) (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let rootLow:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
    let workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
    let gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualSelectedEnlargedCompleteCueCoreMaterial (K:=K) hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner D enc hk blank old baseRest
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let entry:=lift (texActualR6PreparedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h) (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home rootLow
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let ordinal:=parentOrdinal+jSlot*2^texShortExponent s
    let cursor:=parentCursor+jSlot*2^texShortExponent s
    let _wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins

    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let A2:=A1+Int.ofNat (jSlot*(K*m))
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let _H:=W0+Int.ofNat (6*m)
    let Bc:=W0+Int.ofNat ((blocks+2)*m)
    let u:=texShortScale s
    let B0:=W0+Int.ofNat (((blocks+1)*m)-1)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let _F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let _loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let _hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let resume:=lift (texActualR6CoreModeMaterial q W 10 (⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; exact Nat.zero_lt_succ (_+19)⟩:Fin W.movingCopy))
    let _saved:=W0+Int.ofNat (7*m+1)
    let _Hdr:=texActualLateMovingFullHeaderWriterMaterial hd hr gr
    let _guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let _nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    TexActualRecursiveFrameInputMaterial zero entry workHigh token first last U V source epochStart row s K (blocks+15)
      A1 Bp parent parentLogical parentOrdinal parentCursor ownsA ownsB writesA writesB →
    TexActualMovingPhysicalInputMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg D enc
      (lift (if ordinary then texActualR6MovingSaverModeMaterial q W else texActualR6MovingIncomingModeMaterial q W))
      ordinary A2 W0 Bc B0 ALo m u e jSlot logical head used center sign x →
    ∀ (pre:TexActualMovingAttainedPreChildPacketMaterial S P source coins zero entry returned workHigh token first last U V
      read marked permanentA stationaryB recordLeft (texEpochIncomingSlotProtected hp) epochStart price row s jSlot e K (blocks+15)
      A2 W0 Bc x logical ordinal coin cursor latch ownsA ownsB writesA writesB),
    TexActualMovingAttainedPreChildPhysicalMaterial h0 hc hb hp hB hd hh hr hg D enc blank
      A2 W0 Bc m ordinary used head center sign logical x pre.child →
    ∀ packet:TexActualMovingEarnedCallerPacketMaterial S P source coins epochStart price row (arity s) jSlot e K (blocks+15)
      A2 W0 Bc read marked permanentA (texEpochIncomingSlotProtected hp)
      (fun w=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)) ownsA ownsB
      x (0:Fin 1) ordinal coin cursor latch logical,
    packet.child=pre.child → packet.resumed.state=resume →
    (∀ z,z<A2∨A2+Int.ofNat (K*m)≤z→packet.resumed.tapeA z=pre.child.tapeA z) →
    (∀ z,z<Bc∨Bc+Int.ofNat ((blocks+15)*m)≤z→packet.resumed.tapeB z=pre.child.tapeB z) →
    (∀ i<e,let y:=packet.resumed.tapeB (Bc+Int.ofNat i);let x:=pre.child.tapeB (Bc+Int.ofNat i)
      (token y,first y,last y)=(token x,first x,last x)) →
    (e=0→token (packet.resumed.tapeB Bc)=false) →
    TexActualMovingEarnedPhysicalInletMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D enc blank
      resume ordinary A2 W0 Bc B0 ALo m u e jSlot center sign used head logical packet.logicalOut x packet.resumed ∧
      (∀ z,z<A2∨A2+Int.ofNat (K*m)≤z → packet.resumed.tapeA z=x.tapeA z) :=by
  intro blocks allLanes ingress W A BSize Q old baseRest T rootEntry blank blankWord parent x allocatorStop home rootLow workHigh gr raw base U V
    read marked stationaryB recordLeft token first last put unit launch core lift zero returned entry code prod live done S P ordinal cursor wrap Work
    L e m A2 W0 H Bc u B0 ALo F loB hiB resume saved Hdr guide nav parentInput initial pre physical packet sameChild resumeMode aExterior bExterior headerHeld zeroToken
  let child:=pre.child
  have input:=pre.input
  have aRect:=parentInput.2.2.2.2.2.2.2.1
  have bRect:=parentInput.2.2.2.2.2.2.2.2
  have shortB:=initial.shortB
  have right:=initial.right
  have arithMarks:=initial.arith
  have index:=initial.counter
  have callerBp:=physical.callerBp
  have rawHeld:=physical.rawHeld
  have savedData:=physical.saved
  have words:=physical.words
  have cues:=physical.cues
  have signsOut:=physical.signs
  have wallOut:=physical.wall
  have leftPhysical:=physical.left
  have wallPhysical:=physical.reserved
  let resumed:=packet.resumed
  have exterior (z:Int)(hz:z<Bc):resumed.tapeB z=child.tapeB z:=bExterior z (.inl hz)
  have inletRaw:=texActualMovingReturnRawInletFromStrictExteriorMaterial hg h0 hc hb hp hB hd hh hr s k jSlot positive Bp
    x.tapeB child.tapeB resumed.tapeB shortB (fun z lo hi=>right z ((Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))).trans lo) hi) arithMarks index rawHeld callerBp exterior
  have digitsChild:=input.2.2.1
  have chart:=texActualMovingReturnChildHeaderAndColumnsMaterial hA hp hB hp hd hh hr hg raw enc hk source e cursor Bc child resumed logical packet.logicalOut
    (packet.rows++texTwoTapeOriginalQuietReports (run S packet.finish) packet.cur packet.ord 0 2) digitsChild headerHeld zeroToken
    (by
      have same:packet.child=child:=sameChild
      rw [←same]
      exact packet.strictExit)
  have headerOut:=chart.1
  have returnedColumns:=chart.2.1
  obtain ⟨shortOut,_rightOut,arithOut,indexOut⟩:=inletRaw
  have savedFit:W0+Int.ofNat (8*m)≤Bc-1:=(texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect).2.2.2.2.2
  have signFit(l:Fin k):W0+Int.ofNat (8*m+1+l.val)≤Bc-1:=(texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect).2.2.2.2.1 l
  have before (i:Nat)(hi:i≤6*m):W0+Int.ofNat i<Bc:=
    (Int.add_le_add_left (Int.ofNat_le.mpr (show i≤8*m by omega)) W0).trans_lt (show W0+Int.ofNat (8*m)<Bc by omega)
  refine ⟨⟨shortOut,?_,arithOut,indexOut,headerOut,?_,?_,?_,?_,
    resumeMode,?_,?_,?_,returnedColumns⟩,?_⟩
  · intro z lo hi
    have zBefore:z<Bc:=by omega
    rw [exterior z zBefore]
    by_cases equal:z=Bc-1
    · subst z
      change decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (child.tapeB (Bc-1))=(1:Fin 2))=decide (Bc-1=Bc-1)
      rw [callerBp]
      simp
    · have zBelow:z<Bc-1:=by omega
      have factor:=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr
        (child.tapeB z) (x.tapeB z) (rawHeld z zBelow)
      exact (congrArg (fun t:Fin 2=>decide (t=(1:Fin 2))) factor.2.2.2).trans (right z lo hi)
  · intro l
    have h:W0+Int.ofNat (8*m+1+l.val)<Bc:=by have t:=signFit l; omega
    rw [exterior _ h]
    exact signsOut l
  · intro i hi
    rw [exterior _ (before i hi)]
    exact leftPhysical i hi
  · intro z lo hi
    rw [exterior z (hi.trans_lt (show W0+Int.ofNat (8*m)<Bc by omega))]
    exact wallPhysical z lo hi
  · intro isOrdinary
    have h:=savedData isOrdinary
    refine ⟨?_,?_⟩
    · intro i hi
      have mp:0<m:=Nat.two_pow_pos _
      have bound:H+Int.ofNat i≤W0+Int.ofNat (8*m):=by
        dsimp only [H]
        have hc:Int.ofNat (6*m+i)≤Int.ofNat (8*m):=Int.ofNat_le.mpr (show 6*m+i≤8*m by omega)
        rw [show Int.ofNat (6*m+i)=Int.ofNat (6*m)+Int.ofNat i from (Int.ofNat_add_ofNat _ _).symm] at hc
        omega
      rw [exterior _ (bound.trans_lt (show W0+Int.ofNat (8*m)<Bc by omega))]
      exact h.1 i hi
    · intro l i hi
      have bound:saved+Int.ofNat i≤W0+Int.ofNat (8*m):=by
        dsimp only [saved]
        have hc:Int.ofNat (7*m+1+i)≤Int.ofNat (8*m):=Int.ofNat_le.mpr (show 7*m+1+i≤8*m by omega)
        rw [show Int.ofNat (7*m+1+i)=Int.ofNat (7*m+1)+Int.ofNat i from (Int.ofNat_add_ofNat _ _).symm] at hc
        omega
      rw [exterior _ (bound.trans_lt (show W0+Int.ofNat (8*m)<Bc by omega))]
      exact h.2 l i hi
  · intro l i hi
    rw [exterior _ (before i hi)]
    exact words l i hi
  · intro l z lo hi
    rw [exterior z hi]
    exact cues l z lo hi
  · intro i hi
    rw [exterior _ (before i hi)]
    exact wallOut i hi
  · intro z hz
    have mp:0<m:=Nat.two_pow_pos e
    have km:4*m<K*m:=Nat.mul_lt_mul_of_pos_right (show 4<K by omega) mp
    have off:z<A2∨A2+Int.ofNat (4*m)<z:=by
      rcases hz with h|h
      · exact Or.inl h
      · exact Or.inr ((Int.add_lt_add_left (Int.ofNat_lt.mpr km) A2).trans_le h)
    exact (aExterior z hz).trans (physical.aExterior z off)

end TwoTapes.Physical.Preparation
