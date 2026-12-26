module
public import WindowTexActualRootPositiveReturnedChartPacketMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Package the one actual native same-receipt positive return
chart and raw exterior in the small typed returned packet.
The actual receipt is eliminated only once, outside the large
selected outer table composition. No future execution supplied. -/
theorem texActualRootPositiveReceiptReturnedChartPacketMaterial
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
    let _wrapAt:=fun (cfg:Configuration q A B)(virtual:Fin v)(ord co cur:Nat)
      (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))=>
      texActualNonrootPhysicalWrap (u:=u) cfg virtual ord co cur lat
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationary recordLeft
      epochStart price 0 s K SB 0 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB →
    Nonempty (TexActualRootPositiveReturnedChartPacketMaterial P source coins returned read marked epochStart price s K SB Bp
      c logical ctrl ordinal coin cursor latch ownsA ownsB
      (texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP)
      (texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG)
      (fun w=>rulerLowBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w)))
      (fun w=>rulerHighBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w)))
      (texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg))
      (fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w))))
      (fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w))))
      recordLeft (texActualEpochRootRecordEndReadMaterial hd hh hr hg)
      (texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E)) :=by
  intro A B U V read marked token first last permanentA stationary recordLeft _wrapAt actual
  have chosen:=texActualRootPositiveReceiptClosingChartsExteriorMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E raw P source coins returned
    epochStart price s K SB Bp c logical ctrl ordinal coin cursor latch ownsA ownsB positive tracks
    permanentOpen guideOpen masterOpen endOpen headerOpen actual
  obtain ⟨paid,finish,virt,ord,co,cur,lat,rows,output,tree,pos,mode,aAt,bAt,work,exit,curAt,ordAt,visits,
    permanent,guide,master,endChart,leftChart,columns,header,beginAt,stopAt,cert,exteriorA,exteriorB⟩:=chosen
  exact ⟨{
    paid:=paid
    finish:=finish
    virt:=virt
    ord:=ord
    co:=co
    cur:=cur
    lat:=lat
    rows:=rows
    output:=output
    tree:=tree
    positive:=pos
    mode:=mode
    headA:=aAt
    headB:=bAt
    actualWork:=work
    actualExit:=exit
    curAt:=curAt
    ordAt:=ordAt
    visits:=visits
    permanent:=permanent
    guide:=guide
    master:=master
    endChart:=endChart
    leftChart:=leftChart
    columns:=columns
    header:=header
    beginAt:=beginAt
    stopAt:=stopAt
    cert:=cert
    exteriorA:=exteriorA
    exteriorB:=exteriorB
  }⟩

end TwoTapes.Physical.Preparation
