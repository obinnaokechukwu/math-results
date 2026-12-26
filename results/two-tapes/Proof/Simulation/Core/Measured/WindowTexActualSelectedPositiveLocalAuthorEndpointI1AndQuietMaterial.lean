module
public import WindowTexActualSelectedPositiveReachedI1AndQuietMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Transfer the actual authored local endpoint through the
literal global run configuration equality, then apply the
existing exact positive I1/quiet Work adapter. The two tapes
and heads are genuinely identical to the measured author;
this consumes its true native charts without choosing another
physical witness or expanding the complete factory. -/
theorem texActualSelectedPositiveLocalAuthorEndpointI1AndQuietMaterial {q perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))))
    (E : Fin p≃(Fin k→Fin g×Bool)) (kPos : 0<k)
    (zero entry returned : Fin q)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart s K SB ordinal cursor coin paid : Nat) (positive : 0<s) (D0 : Int)
    (logical : TexActualVirtualRecordMaterial k g)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int→Prop)
    (sourceDate : cursor=epochStart) (clockCredit : cursor≤ordinal+1)
    (available : ∀ i<2^s,∃ cmd,source (cursor+i)=some cmd)
    (frameA : ∀ z,0≤z → z<Int.ofNat (K*2^s) → ownsA z∧writesA z)
    (frameB : ∀ z,D0-Int.ofNat s≤z → z<D0-Int.ofNat s+Int.ofNat (SB*2^s) → ownsB z∧writesB z)
    (recordOwn : ∀ i≤4*2^s,ownsB (D0+Int.ofNat i))
    (blank : Fin g) (blankWord : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let gr:=texEpochRecordGuidePos hg
    ∀ (S : Table q A B) (seed : Configuration q A B) (auth : Configuration 3 A B),
    let R:=run S seed
    let out:=R paid
    out=⟨entry,auth.tapeA,auth.tapeB,auth.headA,auth.headB⟩ → auth.headA=0 → auth.headB=D0-Int.ofNat s →
    (∀ t<paid,(R t).state≠zero) →
    (∀ i,0<i → i≤s → let w:=auth.tapeB (D0-Int.ofNat i);
      let code:=texActualRootUnaryHeaderReadMaterial hr hg w
      texActualSharedUnitTokenMaterial hr gr w=true ∧ rulerLowBit (texHeaderFlags hd code)=decide (i=s) ∧
      rulerHighBit (texHeaderFlags hd code)=decide (i=1)) →
    (∀ i≤4*2^s,∀ j : Fin k,
      texActualSharedUnitLaneMaterial hp hd hh hr gr E (auth.tapeB (D0+Int.ofNat i)) j=
        (logical.data j (logical.head j-2*Int.ofNat (2^s)+Int.ofNat i),decide (i=2*2^s))) →
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base))))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let baseCodec:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let lastBit:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr E
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let wrap (x : Configuration q A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x (0:Fin 1) ordinal coin cursor latch
    TexActualRecursiveFrameInputMaterial zero entry high token first lastBit U V source epochStart 0 s K SB
      0 (D0-Int.ofNat s) out logical ordinal cursor ownsA ownsB writesA writesB ∧
    (∀ t≤paid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) :=by
  intro A B gr S seed auth R out endpoint authA authB away authHeader authCols raw baseCodec U V read high token first lastBit put unit launch P wrap
  have atMode : out.state=entry:=congrArg (fun z : Configuration q A B=>z.state) endpoint
  have aEq:=congrArg (fun z : Configuration q A B=>z.headA) endpoint
  have bEq:=congrArg (fun z : Configuration q A B=>z.headB) endpoint
  have tapeEq:=congrArg (fun z : Configuration q A B=>z.tapeB) endpoint
  have atA : out.headA=0:=aEq.trans authA
  have atB : out.headB=D0-Int.ofNat s:=bEq.trans authB
  have sameB : out.tapeB=auth.tapeB:=tapeEq
  have header (i : Nat) (hi : 0<i) (bound : i≤s) : let w:=out.tapeB (D0-Int.ofNat i);
      let code:=texActualRootUnaryHeaderReadMaterial hr hg w
      texActualSharedUnitTokenMaterial hr gr w=true ∧ rulerLowBit (texHeaderFlags hd code)=decide (i=s) ∧
      rulerHighBit (texHeaderFlags hd code)=decide (i=1) :=by
    rw [sameB]
    exact authHeader i hi bound
  have cols (i : Nat) (hi : i≤4*2^s) (j : Fin k) :
      texActualSharedUnitLaneMaterial hp hd hh hr gr E (out.tapeB (D0+Int.ofNat i)) j=
        (logical.data j (logical.head j-2*Int.ofNat (2^s)+Int.ofNat i),decide (i=2*2^s)) :=by
    rw [sameB]
    exact authCols i hi j
  exact texActualSelectedPositiveReachedI1AndQuietMaterial ha0 hN hw ha hA hp hB hd hh hr hg hinner E kPos zero entry returned
    source coins epochStart s K SB ordinal cursor coin paid positive D0 logical latch ownsA ownsB writesA writesB
    sourceDate clockCredit available frameA frameB recordOwn blank blankWord S seed atMode atA atB away header cols

end TwoTapes.Physical.Preparation
