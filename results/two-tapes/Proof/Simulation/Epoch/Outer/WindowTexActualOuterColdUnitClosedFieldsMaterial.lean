module
public import WindowTexActualUnit13ReturnedPhysicalCustodyMaterial
public import WindowTexActualUnit13PackedWitnessMaterial
public import WindowTexActualRootReturnedClosingObserversMaterial
public import WindowTexActualRootReturnedUVCloseColumnsMaterial
public import WindowTexActualEpochUnitCloseVirtualPermanentMaterial
public import WindowTexActualOuterClosedEpochChartsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual cold-root unit closure, using the same returned unit
receipt and actual measured five-column copyback fields. The
full permanent tuple and next center bounds are derived from
the source-driven unit virtual run. The original master and
absent header survive the actual receipt and read-only close B
echo. This is the genuine next initializer chart at s=0. -/
theorem texActualOuterColdUnitClosedFieldsMaterial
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
    (returned growEntry : Fin q) (price K SB : Nat) (D0 : Int)
    (c result : Configuration q (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (logical : TexActualVirtualRecordMaterial k g) (ctrl : Fin v)
    (ownsA ownsB : Int→Prop)
    (witness : TexActualUnit13RunWitnessMaterial q v (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) k g)
    (cold : ∀ j,logical.head j=0)
    (permanentOpen : ∀ z j,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j=
      (logical.data j z,decide (z=0)))
    (masterOpen : let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB D0);
      rulerLowBit (unitRulerBits w)=true ∧ rulerHighBit (unitRulerBits w)=true)
    (headerOpen : texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) (c.tapeB (D0-1))=false)
    (mode : result.state=growEntry) (aEcho : result.headA=witness.finish.headA) (bEcho : result.headB=witness.finish.headB)
    (bHeld : result.tapeB=witness.finish.tapeB)
    (copied : ∀ i<5,∀ j,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
      (result.tapeA (witness.finish.headA-2+Int.ofNat i)) j=
      texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E
        (witness.finish.tapeB (witness.finish.headB+Int.ofNat i)) j)
    (exterior : ∀ z,z<witness.finish.headA-2 ∨ witness.finish.headA+2<z → result.tapeA z=witness.finish.tapeA z) :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec (texPreparedBankCountCodec hA hp hB hp hd hr raw) hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let marked:=fun w j=>V.marked (U.keepB w) j
    let token:=fun w=>U.token (U.keepB w)
    let permanentA:=fun w : Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let stationary:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    TexActualUnit13EndpointMaterial P source coins returned read marked token permanentA stationary recordLeft
      0 price 0 K SB 0 D0 c logical ctrl 0 0 0 none ownsA ownsB witness.finish witness.virt witness.ord witness.coin witness.cursor witness.latch
      witness.rows witness.logicalOut witness.tree →
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let master:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    let gr:=texEpochRecordGuidePos hg
    TexActualOuterClosedEpochChartsMaterial readA
      (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
      (texActualSharedUnitTokenMaterial hr gr)
      (fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))))
      (fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))))
      growEntry D0 0 result witness.logicalOut :=by
  intro A B U V read marked token permanentA stationary recordLeft actual readA master gr
  have fields:=texActualUnit13EndpointFieldsMaterial P source coins returned read marked token permanentA stationary recordLeft
    0 price 0 K SB 0 D0 c logical ctrl 0 0 0 none ownsA ownsB witness.finish witness.virt witness.ord witness.coin witness.cursor witness.latch
    witness.rows witness.logicalOut witness.tree actual
  have custody:=texActualUnit13ReturnedPhysicalCustodyMaterial P source coins returned read marked token permanentA stationary recordLeft
    0 price 0 K SB 0 D0 c logical ctrl 0 0 0 none ownsA ownsB witness.finish witness.virt witness.ord witness.coin witness.cursor witness.latch
    witness.rows witness.logicalOut witness.tree actual
  obtain ⟨_,headA,headB,caller,_,_,_,deep,stationaryHeld,_⟩:=custody
  have deepA (z : Int) : texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (witness.finish.tapeA z)=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (c.tapeA z):=by
    have eq:=deep z
    exact Option.some.inj eq
  have heldB : master (witness.finish.tapeB D0)=master (c.tapeB D0):=by
    have eq:=stationaryHeld 0 (by decide)
    rw [show Int.ofNat 0=(0:Int) from rfl,Int.add_zero] at eq
    exact (texActualRootReturnedStationaryMasterAndEndMaterial (a:=A) h0 hc hb hp hB hd hh hr hg _ _ eq).1
  have outside (z : Int) (j : Fin k) (off : z<(-2:Int) ∨ 2<z) :
      readA (result.tapeA z) j=(logical.data j z,decide (z=0)):=by
    rw [exterior z (by rw [headA]; exact off)]
    have pair:=texActualRootReturnedDeepAObserversMaterial ha0 hN hw ha hA hp EP EG _ _ (deepA z)
    exact (congrFun pair.1 j).trans (permanentOpen z j)
  have inside (i : Nat) (hi : i<5) (j : Fin k) :
      readA (result.tapeA ((-2:Int)+Int.ofNat i)) j=
        texActualSharedUnitLaneMaterial hp hd hh hr gr E (witness.finish.tapeB (D0+Int.ofNat i)) j:=by
    have eq:=copied i hi j
    rw [headA,headB] at eq
    exact eq
  have exactReader (w : Fin B) (j : Fin k) :
      texActualSharedUnitLaneMaterial hp hd hh hr gr E w j=(read w j,marked w j):=
    texActualRootReturnedUVRawColumnMaterial hA hp hB hp hd hh hr hg raw E w j
  have exit:=fields.2.2.2.2.1
  have permanent:=texActualEpochUnitCloseVirtualPermanentMaterial source D0 read marked
    (texActualSharedUnitLaneMaterial hp hd hh hr gr E) readA c witness.finish result logical witness.logicalOut witness.rows
    cold exactReader exit inside outside
  obtain ⟨reports,virtual,_,_,_⟩:=exit
  have masters (i : Nat) (hi : i<2^0) : let w:=master (result.tapeB (D0+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0)∧rulerHighBit (unitRulerBits w)=decide (i+1=2^0):=by
    have zero : i=0:=by omega
    subst i
    change rulerLowBit (unitRulerBits (master (result.tapeB (D0+0))))=true ∧
      rulerHighBit (unitRulerBits (master (result.tapeB (D0+0))))=true
    rw [Int.add_zero,bHeld,heldB]
    exact masterOpen
  have initialLo : ∀ j,-Int.ofNat (2^0-1)≤logical.head j:=by intro j; rw [cold j]; decide
  have initialHi : ∀ j,logical.head j≤Int.ofNat (2^0-1):=by intro j; rw [cold j]; decide
  exact texActualOuterClosedEpochChartsFromMeasuredCloseMaterial readA
    (fun w=>rulerLowBit (unitRulerBits (master w))) (fun w=>rulerHighBit (unitRulerBits (master w)))
    (texActualSharedUnitTokenMaterial hr gr)
    (fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))))
    (fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))))
    growEntry D0 0 result source logical witness.logicalOut reports virtual initialLo initialHi
    mode (aEcho.trans headA) (bEcho.trans headB) permanent masters
    (fun i positive cap=>False.elim (by omega)) (fun _=>by rw [bHeld,caller];exact headerOpen)

end TwoTapes.Physical.Preparation
