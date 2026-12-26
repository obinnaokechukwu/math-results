module
public import WindowTexActualSelectedStrictChildInputFromReachedColumnsMaterial
public import WindowTexActualLateChildEntranceRawColumnsMaterial
public import WindowTexActualLaneGuideThreeReturnMaterial
public import WindowTexActualLateDirectIngressCodeThreeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.Schedule TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual reached late sibling has precisely the strict recursive
input provided by the measured child deposit and the genuinely attained
parent window chart. The current parent grants and contiguous original
source determine its date and leases; both independent physical record
markers and raw return instruction are actual reached physical fields. No completed child I1 or recursive run is assumed. -/
theorem texActualLateReachedStrictChildInputFromChartMaterial
    {q a b r p pa pb h k g : Nat}
    (hA : 0<ConsumedPackedA a) (hrA : 0<r) (hb : 0<b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb) (E : Fin p≃(Fin k→Fin g×Bool)) (kPos : 0<k)
    (zero entry : Fin q) (high : Fin (2*TexPreparedChildA r a)→Bool)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (epochStart row s j K n : Nat) (positive : 0<s) (live : j<arity s) (kRoom : 8≤K)
    (A1 Bp Aj Bc : Int)
    (parent child : Configuration q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (station : Configuration q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (parentLogical childLogical : TexActualVirtualRecordMaterial k g) (center:Fin k→Nat)
    (centerEq:∀ l,texActualFixedRecordCoordinate parentLogical (2^s) (center l) l=childLogical.head l)
    (left:∀ l,2*2^texShortExponent s≤center l)
    (right:∀ l,center l+2*2^texShortExponent s≤4*2^s)
    (ordinal cursor childOrdinal childCursor : Nat)
    (ownsA ownsB writesA writesB : Int→Prop) :
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let gr:=texEpochRecordGuidePos hg
    let e:=texShortExponent s
    let m:=2^e
    let L:=2^s
    let SB:=n+15
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
      A1 Bp parent parentLogical ordinal cursor ownsA ownsB writesA writesB →
    Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(n+2)*m) →
    Aj=A1+Int.ofNat (j*(K*m)) →
    child.state=(if e=0 then zero else entry) →
    child.headA=Aj → child.headB=Bc →
    (∀ i<e,let w:=unitRulerOld hr (stationarySlotOld gr (child.tapeB (Bc+Int.ofNat i)))
      (texChildHeaderPackedWriter hd).token w=true ∧
      (texChildHeaderPackedWriter hd).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hd).last w=decide (i+1=e)) →
    (e=0→texActualSharedUnitTokenMaterial hr gr (child.tapeB Bc)=false ∧ high (child.tapeA Aj)=true) →
    (∀ l i,i≤4*m →
      E (stationaryTaggedSlotData hp (texHeaderBody hd
        (unitRulerOld hr (stationarySlotOld gr (child.tapeB (Bc+Int.ofNat e+Int.ofNat i)))))) l=
      texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld gr (station.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l) →
    TexActualVirtualStationaryColumns L
      (fun w l=>(texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w) l).1)
      (fun w l=>(texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w) l).2)
      (fun i=>station.tapeB ((Bp+Int.ofNat s)+Int.ofNat i.val)) parentLogical childLogical →
    (∀ i≤4*m,texEpochRecordLeftRead hg (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) →
    (∀ i≤4*m,stationaryTaggedSlotLast (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr
      (child.tapeB (Bc+Int.ofNat e+Int.ofNat i)))))=(if i=4*m then (1:Fin 2) else 0)) →
    unitRulerBits (stationarySlotOld gr (child.tapeB (Bc-1)))=texLateDirectReturnCode →
    childCursor=cursor+j*m → childOrdinal=ordinal+j*m →
    e<s ∧ (ownsB (Bc-1)∧writesB (Bc-1)) ∧
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart (row*arity s+j) e K SB
      Aj Bc child childLogical childOrdinal childCursor ownsA ownsB writesA writesB ∧
    texActualLaneGuideCallerCode gr (child.tapeB (Bc-1))=3 ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
    ∀ i≤4*m,stationaryTaggedSlotLast (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr
      (child.tapeB (Bc+Int.ofNat e+Int.ofNat i)))))=(if i=4*m then (1:Fin 2) else 0) := by
  intro base U V token first last gr e m L SB input bLayout aLayout childMode headA headB header unitGate
    deposited chart childLeft childEnd childCode arriveCursor arriveOrdinal
  have columns:=texActualLateChildEntranceRawColumnsMaterial hA hrA hb hp hd hh hr hg raw E
    L m (Bp+Int.ofNat s) (Bc+Int.ofNat e) station child parentLogical childLogical
    center left right centerEq chart deposited
  obtain ⟨strict,caller,actual⟩:=
    texActualSelectedStrictChildInputFromReachedColumnsMaterial hA hrA hb hp hd hr hg raw E kPos zero entry high source
      epochStart row s j K n positive live kRoom A1 Bp Aj Bc parent child parentLogical childLogical
      ordinal cursor childOrdinal childCursor ownsA ownsB writesA writesB input bLayout aLayout childMode headA headB
      header unitGate columns arriveCursor arriveOrdinal
  exact ⟨strict,caller,actual,childCode,childLeft,childEnd⟩

end TwoTapes.Physical.Preparation
