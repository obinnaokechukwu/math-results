module
public import WindowTexActualEpochSelectedUnitMasterOpeningLaunchMaterial
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualSelectedFixedUnitEndpointMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual first epoch from cold input: the genuine fixed 16-paid
root launch supplies the exact original I1 to the real selected
unit bank. On the same chosen P the 16 preparation ticks are
quiet and the next one accepted source command has the actual 13
paid recursive I4 unit receipt. The initial source command and
physical frame grants are genuine explicit inputs. No new root
record, physical trace, or future child is assumed. The physical
root-return and closing transfers remain to be joined. -/
theorem texActualEpochSelectedColdUnitServiceMaterial {q perm guides base p h k g opening closing : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (D : (Fin (k+1) → Bool)≃Fin h) (EP : Fin perm≃(Fin k → Fin g×Bool)) (EG : Fin guides≃(Fin k → Bool))
    (E : Fin p≃(Fin k → Fin g×Bool))
    (coldA : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)))
    (coldB : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (blank : Fin g) (ordinary : Int → Fin g) (Bparent : Int)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))))
    (kPos : 0<k) (K price : Nat) (Kroom : 8≤K) (priceEnough : 13≤price)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (cmd : OriginalPaperParallelAction k (Fin g)) (available0 : source 0=some cmd)
    (ownsA ownsB writesA writesB : Int → Prop)
    (leaseA : ∀ z,(-2:Int)≤z → z≤2 → ownsA z)
    (leaseB : ∀ i≤4,ownsB (Bparent+Int.ofNat i)∧writesB (Bparent+Int.ofNat i))
    (writeMark : writesA 0) (callerOwn : ownsB (Bparent-1)) (callerWrite : writesB (Bparent-1))
    (grantA : ∀ z,0≤z → z<Int.ofNat K → ownsA z∧writesA z)
    (grantB : ∀ z,Bparent≤z → z<Bparent+Int.ofNat (k+15) → ownsB z∧writesB z) :
    let gr:=texEpochRecordGuidePos hg
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    ∀ (core : Table q A B) (other : TexActualEpochGlobalPhaseTablesMaterial A B opening closing)
      (peek rootEntry zero producerOld liveOld doneOld returnedOld : Fin q)
      (home low : Fin (TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) → Bool),
    peek≠producerOld → peek≠liveOld → zero≠returnedOld →
    let rest : TexActualEpochGlobalPhaseTablesMaterial A B opening closing :=
      {other with unitClose:=texActualEpochUnitRootCloseMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hd hh hr hg EP E}
    let openingTable:=texActualEpochUnitRootOpenMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D EP E
    let T:=texActualEpochUnitOpenAuthorPhasesMaterial hd hr gr rest openingTable
    let extra:=texActualEpochGlobalExtraMaterial opening closing
    let H:=texChildHeaderPackedWriter hd
    let rawToken:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) rawToken T peek rootEntry zero
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let c : Configuration 12 A B:=
      ⟨0,(fun z=>texActualEpochRootProductOrdinaryInputWordMaterial ha0 hN hw ha hA hp EP EG coldA blank (ordinary z)),
        (fun _=>coldB),0,Bparent⟩
    let DO:=texActualEpochNamedBankMaterial q T 0
    let seed : Configuration (q+extra+1) A B:=
      ⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DO c.state),c.tapeA,c.tapeB,c.headA,c.headB⟩
    let R:=run S seed
    let out:=R 16
    let logical : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else blank,fun _=>0⟩
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let guideA:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
    let _readB:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    let endRead:=texActualEpochRootRecordEndReadMaterial hd hh hr hg
    let master:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let zeroMode:=texActualEpochSentinelOldModeMaterial opening closing zero
    let _entryMode:=texActualEpochSentinelOldModeMaterial opening closing rootEntry
    let returned:=texActualEpochSentinelOldModeMaterial opening closing returnedOld
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base))))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let baseCodec:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let marked:=fun w j=>V.marked (U.keepB w) j
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr E
    let stationary:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    let permanentA:=fun w : Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial coldB
    let P:=texUnitSplitOriginalProgram S zeroMode returned launch high unit
    let wrap (x : Configuration (q+extra+1) A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x (0:Fin 1) 0 0 0 (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    TexEpochMeasuredBankCut S seed 16 zeroMode ownsA ownsB ∧
    (∀ t≤16,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R 0 0 0 t)) ∧
    (∀ z j,readA (out.tapeA z) j=(logical.data j z,decide (z=0))) ∧
    (∀ z j,guideA (out.tapeA z) j=false) ∧
    (rulerLowBit (unitRulerBits (master (out.tapeB Bparent)))=true ∧ rulerHighBit (unitRulerBits (master (out.tapeB Bparent)))=true) ∧
    texActualLaneGuideCallerCode gr (out.tapeB (Bparent-1))=0 ∧ rawToken (out.tapeB (Bparent-1))=false ∧
    H.first (unitRulerOld hr (stationarySlotOld gr (out.tapeB (Bparent-1))))=false ∧
    H.last (unitRulerOld hr (stationarySlotOld gr (out.tapeB (Bparent-1))))=false ∧
    (∀ i<5,endRead (out.tapeB (Bparent+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0)) ∧
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationary recordLeft
      0 price 0 0 K (k+15) 0 Bparent out logical (0:Fin 1) 0 0 0 none ownsA ownsB :=by
  intro gr A B core other peek rootEntry zero producerOld liveOld doneOld returnedOld home low peekProd peekLive zeroReturned rest openingTable T extra H rawToken S c DO seed R out logical readA guideA readB endRead master high zeroMode
    entryMode returned raw baseCodec U V read marked token first last put stationary recordLeft permanentA unit launch P wrap
  obtain ⟨openCut,homeA,homeB,perm,guide,cols,ends,_lefts,_laneGuides,zeroToken,rootHigh,masterBits,code,callerToken,callerFirst,callerLast,_awayA,_awayB,_sameA⟩:=
    texActualEpochSelectedUnitMasterOpeningLaunchMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D EP EG E coldA coldB blank ordinary Bparent
      ownsA ownsB writesA writesB leaseA leaseB writeMark callerOwn callerWrite core other peek rootEntry zero producerOld liveOld doneOld home low peekProd peekLive
  have distinct : zeroMode≠returned :=fun eq=>zeroReturned (texActualEpochSentinelOldModeInjectiveMaterial opening closing eq)
  have available : ∀ i<2^0,∃ command,source (0+i)=some command :=by
    intro i hi
    have z : i=0 :=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact ⟨cmd,available0⟩
  have recordOwn : ∀ i<4*2^0+1,ownsB (Bparent+Int.ofNat 0+Int.ofNat i) :=by
    intro i hi
    change i<5 at hi
    simpa only [show Int.ofNat 0=(0:Int) from rfl,Int.add_zero] using (leaseB i (Nat.le_of_lt_succ hi)).1
  have columns : ∀ i<4*2^0+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg E (out.tapeB (Bparent+Int.ofNat 0+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*2^0)),decide (i=2*2^0)) :=by
    intro i hi j
    change i<5 at hi
    have addr : logical.head j+Int.ofNat i-Int.ofNat (2*2^0)=(-2:Int)+Int.ofNat i :=by
      change 0+Int.ofNat i-2=(-2:Int)+Int.ofNat i
      omega
    rw [addr]
    simp only [Nat.pow_zero,Nat.mul_one,show Int.ofNat 0=(0:Int) from rfl,Int.add_zero]
    change texActualSharedUnitLaneMaterial hp hd hh hr gr E
        (out.tapeB (Bparent+Int.ofNat i)) j=
          (if j.val=0 then ordinary ((-2:Int)+Int.ofNat i) else blank,decide (i=2))
    exact cols i hi j
  have input : TexActualRecursiveFrameInputMaterial zeroMode entryMode high token first last U V source 0 0 0 K (k+15)
      0 Bparent out logical 0 0 ownsA ownsB writesA writesB :=
    texActualSelectedFrameInputOfRawColumnsMaterial hA hp hB hp hd hr hg raw E kPos zeroMode entryMode high source 0 0 0 K (k+15)
      0 Bparent out logical 0 0 ownsA ownsB writesA writesB openCut.hit homeA homeB (fun i impossible=>False.elim (Nat.not_lt_zero i impossible))
      (fun _=>⟨zeroToken,rootHigh⟩) recordOwn columns rfl (by decide) available
      (by simpa only [Nat.pow_zero,Nat.mul_one,Int.zero_add] using grantA)
      (by simpa only [Nat.pow_zero,Nat.mul_one] using grantB)
  have receipt := texActualSelectedFixedUnitEndpointMaterial hA hp h0 hc hb hB hp hd hh hr hg raw E kPos S zeroMode entryMode returned distinct high blank coldB permanentA
    source coins 0 price 0 K (k+15) priceEnough (by omega) (by omega) 0 Bparent out logical 0 0 0 none ownsA ownsB writesA writesB input
  have quiet := texActualFixedOldQuietPhysicalPrefixMaterial S zeroMode returned launch high unit (0:Fin 1) seed source coins 0 0 0 16 none openCut.first
  exact ⟨openCut,quiet,perm,guide,masterBits,code,callerToken,callerFirst,callerLast,ends,receipt⟩

end TwoTapes.Physical.Preparation
