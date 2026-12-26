module
public import WindowTexActualRecursiveI4EndpointReceiptMaterial
public import WindowTexActualRootReturnedClosingObserversMaterial
public import WindowTexActualRootReturnedUVCloseColumnsMaterial
public import WindowTexConcreteActualRunRectangleRawMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Eliminate the actual selected positive root endpoint receipt.
The very same reached finish and Work supplies the closing
guide, permanent tuple, master, RecordEnd and returned columns.
The actual recursive proof supplies the receipt; this adapter
does not assume a separate closing run or arbitrary new finish.
The literal same returned raw A/B exterior also follows from
its actual rectangular visits; in particular the caller cell at
Bp-1 cannot have changed during recursive service. -/
theorem texActualRootPositiveReceiptClosingChartsExteriorMaterial
    {q u v perm guides base p h k g pa pb : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (raw : UnaryCountCodec (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))))
      (TexFixedArithRaw (UnitRulerB base)) pa pb)
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
        (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (returned : Fin q) (epochStart price s K SB : Nat) (Bp : Int)
    (c : Configuration q (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (logical : TexActualVirtualRecordMaterial k g) (ctrl : Fin v) (ordinal coin cursor : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB : Int→Prop) (positive : 0<s) (tracks : 0<k)
    (permanentOpen : ∀ z j,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j=
      (logical.data j z,decide (z=logical.head j)))
    (guideOpen : ∀ z,(-3:Int)*Int.ofNat (2^s)≤z → z≤3*Int.ofNat (2^s) → ∀ j,
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (c.tapeA z) j=
        decide (z=logical.head j-2*Int.ofNat (2^s)))
    (masterOpen : ∀ i<2^s,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (Bp+Int.ofNat s+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=2^s))
    (endOpen : ∀ i≤4*2^s,texActualEpochRootRecordEndReadMaterial hd hh hr hg (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=(if i=4*2^s then 1 else 0))
    (headerOpen : ∀ i<s,let w:=c.tapeB (Bp+Int.ofNat i);
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))=decide (i=0) ∧
      rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))=decide (i+1=s)) :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec (texPreparedBankCountCodec hA hp hB hp hd hr raw) hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let marked:=fun w j=>V.marked (U.keepB w) j
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let permanentA:=fun w : Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let stationary:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    let wrapAt:=fun (cfg:Configuration q A B)(virtual:Fin v)(ord co cur:Nat)
      (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))=>
      texActualNonrootPhysicalWrap (u:=u) cfg virtual ord co cur lat
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationary recordLeft
      epochStart price 0 s K SB 0 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB →
    ∃ (paid : Nat) (finish : Configuration q A B) (virt : Fin v) (ord co cur : Nat)
      (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (output : TexActualVirtualRecordMaterial k g) (tree : ClockTree),
      0<paid ∧ finish.state=returned ∧ finish.headA=0 ∧ finish.headB=Bp ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid (wrapAt c ctrl ordinal coin cursor latch)=
        some (wrapAt finish virt ord co cur lat,rows) ∧
      TexActualVirtualExitMaterial source (2^s) cursor (Bp+Int.ofNat s) read marked c finish logical output rows ∧
      cur=cursor+2^s ∧ ord=ordinal+2^s ∧
      (∀ t≤paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrapAt c ctrl ordinal coin cursor latch)=some (z,rs) →
        ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) ∧
      (∀ z j,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (finish.tapeA z) j=
        (logical.data j z,decide (z=logical.head j))) ∧
      (∀ z,(-3:Int)*Int.ofNat (2^s)≤z → z≤3*Int.ofNat (2^s) → ∀ j,
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (finish.tapeA z) j=
          decide (z=logical.head j-2*Int.ofNat (2^s))) ∧
      (∀ i<2^s,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (finish.tapeB (Bp+Int.ofNat s+Int.ofNat i));
        rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=2^s)) ∧
      (∀ i≤4*2^s,texActualEpochRootRecordEndReadMaterial hd hh hr hg (finish.tapeB (Bp+Int.ofNat s+Int.ofNat i))=(if i=4*2^s then 1 else 0)) ∧
      (∀ i≤4*2^s,recordLeft (finish.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0)) ∧
      (∀ i≤4*2^s,∀ j,texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E (finish.tapeB (Bp+Int.ofNat s+Int.ofNat i)) j=
        (output.data j (logical.head j-2*Int.ofNat (2^s)+Int.ofNat i),
          decide (logical.head j-2*Int.ofNat (2^s)+Int.ofNat i=output.head j))) ∧
      (∀ i<s,let w:=finish.tapeB (Bp+Int.ofNat i);
        texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
        rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))=decide (i=0) ∧
        rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))=decide (i+1=s)) ∧
      texActualTreeBegin tree=0 ∧ texActualTreeStop tree=paid ∧
      ClockTree.TexActualExponentCertificate source epochStart price s 0 tree ∧
      (∀ z,z<0 ∨ Int.ofNat (K*2^s)≤z → finish.tapeA z=c.tapeA z) ∧
      (∀ z,z<Bp ∨ Bp+Int.ofNat (SB*2^s)≤z → finish.tapeB z=c.tapeB z) :=by
  intro A B U V read marked token first last permanentA stationary recordLeft wrapAt actual
  obtain ⟨paid,finish,virt,ord,co,cur,lat,rows,output,tree,pos,mode,headA,headB,work,exit,curAt,ordAt,visits,_firstness,header,Akeep,
    Bkeep,left,_unitLeft,_unit,beginAt,stopAt,cert⟩:=actual
  have deepA (z : Int) : texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (finish.tapeA z)=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (c.tapeA z):=by
    have eq:=Akeep paid le_rfl (wrapAt finish virt ord co cur lat) rows work z
    change some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (finish.tapeA z))=
      some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (c.tapeA z)) at eq
    exact Option.some.inj eq
  have stableB (i : Nat) (hi : i≤4*2^s) :
      texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (finish.tapeB (Bp+Int.ofNat s+Int.ofNat i))=
        texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (Bp+Int.ofNat s+Int.ofNat i)) ∧
      texActualEpochRootRecordEndReadMaterial hd hh hr hg (finish.tapeB (Bp+Int.ofNat s+Int.ofNat i))=
        texActualEpochRootRecordEndReadMaterial hd hh hr hg (c.tapeB (Bp+Int.ofNat s+Int.ofNat i)):=by
    have eq:=Bkeep i hi
    change stationary (some (.inr (finish.tapeB (Bp+Int.ofNat s+Int.ofNat i))))=
      stationary (some (.inr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i)))) at eq
    exact texActualRootReturnedStationaryMasterAndEndMaterial (a:=A) h0 hc hb hp hB hd hh hr hg _ _ eq
  have exitHold:=exit
  obtain ⟨_reports,_virtual,_events,_entryChart,exitChart⟩:=exitHold
  have cols:=texActualRootReturnedUVCloseColumnsMaterial hA hp hB hp hd hh hr hg raw E
    (2^s) (Bp+Int.ofNat s) finish.tapeB logical output exitChart
  have rectangle:=texConcreteActualRunRectangleRawMaterial (originalPaperPreDriver P) source coins
    0 (Int.ofNat (K*2^s)) Bp (Bp+Int.ofNat (SB*2^s)) paid (wrapAt c ctrl ordinal coin cursor latch)
    (wrapAt finish virt ord co cur lat) rows work (fun t ht z rs r=>by
      simpa only [Int.zero_add] using (visits t ht.le z rs r).2)
  refine ⟨paid,finish,virt,ord,co,cur,lat,rows,output,tree,pos,mode,headA,headB,work,exit,curAt,ordAt,?_,?_,?_,?_,?_,left positive,cols,?_,beginAt,stopAt,cert,?_,?_⟩
  · intro t ht z rs atRun
    exact (visits t ht z rs atRun).1
  · intro z j
    have pair:=texActualRootReturnedDeepAObserversMaterial ha0 hN hw ha hA hp EP EG _ _ (deepA z)
    exact (congrFun pair.1 j).trans (permanentOpen z j)
  · intro z lo hi j
    have pair:=texActualRootReturnedDeepAObserversMaterial ha0 hN hw ha hA hp EP EG _ _ (deepA z)
    exact (congrFun pair.2 j).trans (guideOpen z lo hi j)
  · intro i hi
    have same:=(stableB i (by omega)).1
    rw [same]
    exact masterOpen i hi
  · intro i hi
    exact (stableB i hi).2.trans (endOpen i hi)
  · intro i hi
    let x:=finish.tapeB (Bp+Int.ofNat i)
    let y:=c.tapeB (Bp+Int.ofNat i)
    have h:=header paid le_rfl (wrapAt finish virt ord co cur lat) rows work i hi
    change some (token x,first x,last x)=some (token y,first y,last y) at h
    have eq:=Option.some.inj h
    let j : Fin k:=⟨0,tracks⟩
    have xFields:=texActualSelectedFullReaderColumnMaterial hA hp hB hp hd hr hg raw E x j
    have yFields:=texActualSelectedFullReaderColumnMaterial hA hp hB hp hd hr hg raw E y j
    have tok : texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) x=
        texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) y:=
      xFields.2.2.1.symm.trans ((congrArg Prod.fst eq).trans yFields.2.2.1)
    have lo : rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) x)))=
        rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) y))):=
      xFields.2.2.2.1.symm.trans ((congrArg (fun z=>z.2.1) eq).trans yFields.2.2.2.1)
    have high : rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) x)))=
        rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) y))):=
      xFields.2.2.2.2.symm.trans ((congrArg (fun z=>z.2.2) eq).trans yFields.2.2.2.2)
    exact ⟨tok.trans (headerOpen i hi).1,lo.trans (headerOpen i hi).2.1,high.trans (headerOpen i hi).2.2⟩

  · intro z exterior
    have eq:=rectangle.1 z exterior
    have proj:=congrArg (fun w : Option (TexTwoTapeOriginalWord A B)=>
      match w with | some (.inl x)=>some x | _=>none) eq
    change some (finish.tapeA z)=some (c.tapeA z) at proj
    exact Option.some.inj proj
  · intro z exterior
    have eq:=rectangle.2 z exterior
    have proj:=congrArg (fun w : Option (TexTwoTapeOriginalWord A B)=>
      match w with | some (.inr x)=>some x | _=>none) eq
    change some (finish.tapeB z)=some (c.tapeB z) at proj
    exact Option.some.inj proj

end TwoTapes.Physical.Preparation
