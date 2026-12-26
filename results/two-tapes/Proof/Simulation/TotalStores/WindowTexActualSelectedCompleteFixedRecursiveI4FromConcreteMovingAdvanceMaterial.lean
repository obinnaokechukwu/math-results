module
public import WindowTexActualSelectedCompleteFixedRecursiveI4FromPositiveLocalMaterial
public import WindowTexActualSelectedCompleteFixedPositiveParentFromConcreteMovingAdvanceMaterial
public import WindowTexOriginalActualFixedGlobalPriceFromMeasuredBills
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualSelectedCompleteFixedRecursiveI4FromConcreteMovingAdvanceMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (Kroom:8≤K)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart startupConstant:Nat) (startupRoom:4*(k+10)+2*K+115≤startupConstant)
    (ownsA ownsB writesA writesB:Int→Prop):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let _S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base X.C.hPositive)
    let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let recordLeft:=texEpochRecordLeftRead X.C.hPositive
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let entry:=lift (texActualR6PreparedModeMaterial 0 W)
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let high:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive x)
      | _=>none
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    let recordEnd:=fun w:Fin BSize=>stationaryTaggedSlotLast (texHeaderBody X.B.hd
      (unitRulerOld X.B.hr (stationarySlotOld (texEpochRecordGuidePos X.C.hPositive) w)))
    let price:=texOriginalActualFixedGlobalPrice k K (k+10) startupConstant
    let contract:=fun (s row:Nat) (A1 Bp:Int) (c:Configuration Q A BSize) (logical:TexActualVirtualRecordMaterial k g)
      (ctrl:Fin 1) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (aOwner bOwner:Int→Prop) =>
      TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K (k+10+15)
        A1 Bp c logical ordinal cursor aOwner bOwner writesA writesB →
      (∀i≤4*2^s,recordEnd (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=(if i=4*2^s then (1:Fin 2) else 0)) →
      (∀i≤4*2^s,recordLeft (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price row s K (k+10+15) A1 Bp c logical ctrl ordinal coin cursor latch aOwner bOwner
    (∀ s,(positive:0<s) → ∀ row A1 Bp c logical (_ctrl:Fin 1) ordinal coin cursor latch,
      let localA:=fun z:Int=>A1≤z∧z<A1+Int.ofNat (K*2^s)
      let localB:=fun z:Int=>Bp≤z∧z<Bp+Int.ofNat ((k+10+15)*2^s)
      (∀ e,e<s → ∀ cr Ac Bchild cc lg virt o co cur lat,
        contract e cr Ac Bchild cc lg virt o co cur lat localA localB) →
      TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K (k+10+15)
        A1 Bp c logical ordinal cursor localA localB writesA writesB →
      (∀i≤4*2^s,recordEnd (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=(if i=4*2^s then (1:Fin 2) else 0)) →
      (∀i≤4*2^s,recordLeft (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
      TexActualSelectedCompleteFixedConcreteMovingAdvanceMaterial (K:=K) X hk source coins s epochStart row startupConstant
        positive Kroom A1 Bp logical ordinal coin cursor latch localA localB writesA writesB c) →
    ∀ s row A1 Bp c logical ctrl ordinal coin cursor latch,
      contract s row A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB :=by
  intro a b A BSize W pos close Q S P raw base U V read marked token first last recordLeft lift zero entry returned high permanentA stationaryB recordEnd price contract producer
  have positive:∀ s,0<s → ∀ row A1 Bp c logical ctrl ordinal coin cursor latch,
      let localA:=fun z:Int=>A1≤z∧z<A1+Int.ofNat (K*2^s)
      let localB:=fun z:Int=>Bp≤z∧z<Bp+Int.ofNat ((k+10+15)*2^s)
      (∀ e,e<s → ∀ cr Ac Bchild cc lg virt o co cur lat,
        contract e cr Ac Bchild cc lg virt o co cur lat localA localB) →
      contract s row A1 Bp c logical ctrl ordinal coin cursor latch localA localB:=by
    intro s sPos row A1 Bp c logical ctrl ordinal coin cursor latch localA localB ih input parentEnd parentLeft
    have liveProducer:=producer s sPos row A1 Bp c logical ctrl ordinal coin cursor latch ih input parentEnd parentLeft
    have actual:=texActualSelectedCompleteFixedPositiveParentFromConcreteMovingAdvanceMaterial (K:=K) X hk source coins s epochStart row startupConstant
      sPos Kroom A1 Bp logical ordinal coin cursor latch localA localB writesA writesB c input
      (fun _ h=>h) (fun _ h=>h) startupRoom parentEnd parentLeft liveProducer (fun t row ht Ac Bchild cc lg virt o co cur lat=>ih t ht row Ac Bchild cc lg virt o co cur lat)
    have ctrlEq:ctrl=(0:Fin 1):=Subsingleton.elim _ _
    rw [ctrlEq]
    exact actual
  have enough:13≤price:=(texOriginalActualFixedGlobalPriceCoversBills k K (k+10) startupConstant).1
  exact texActualSelectedCompleteFixedRecursiveI4FromPositiveLocalMaterial X hk Kroom source coins epochStart price enough
    ownsA ownsB writesA writesB positive

end TwoTapes.Physical.Preparation
