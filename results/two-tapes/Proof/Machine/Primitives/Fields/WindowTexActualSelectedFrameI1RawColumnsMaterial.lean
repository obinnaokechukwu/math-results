module
public import WindowTexActualRecursiveI4ExplicitDataMaterial
public import WindowTexActualOuterPreparedUnitReaderFieldsMaterial
public import WindowTexActualOuterASelectedCountCodecMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The raw column of the actual selected full B carrier, using the
literal stationaryTaggedSlotData behind the authored header and
the saved return layer. This is exactly the measured deposit
observation, interpreted by the same chosen finite E as the
selected unit writer and logical reader. -/
def texActualSelectedRecordColumnMaterial {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (j : Fin k) : Fin g×Bool :=
  E (stationaryTaggedSlotData hp (texHeaderBody hd
    (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))) j

/-- Actual logical interpretation of the measured deposited raw
column on the full selected A+B codec, with no new record index
encoding and no substitute observer. The outer A endpoint plane
does not change the native B projection. -/
theorem texActualSelectedFullReaderColumnMaterial {a b r p pa pb h k g : Nat}
    (hA : 0<ConsumedPackedA a) (hrA : 0<r) (hb : 0<b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb) (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (j : Fin k) :
    let gr:=texEpochRecordGuidePos hg
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    V.symbol (U.keepB w) j=(texActualSelectedRecordColumnMaterial hp hd hr hg E w j).1 ∧
    V.marked (U.keepB w) j=(texActualSelectedRecordColumnMaterial hp hd hr hg E w j).2 ∧
    U.token (U.keepB w)=texActualSharedUnitTokenMaterial hr gr w ∧
    U.first (U.keepB w)=rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))) ∧
    U.last (U.keepB w)=rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w))) := by
  intro gr base U V
  have fields:=texActualOuterPreparedUnitReaderFieldsMaterial hA hrA hb hp hd hr hg raw E w j
  exact fields

/-- Exact I1 input from the actual reached physical word chart.
No completed I1, logical tuple decoding, or recursive trace is
assumed: raw measured deposited columns, literal header bits,
actual mode/pose and source date yield the original precise
recursive input predicate on the same selected U/V. All caller
grants remain true physical grants. For zero, token=false is
required, not merely failure of the positive-first classifier.
The actual mounted ingress producer must supply these raw facts. -/
theorem texActualSelectedFrameInputOfRawColumnsMaterial
    {q a b r p pa pb h k g : Nat}
    (hA : 0<ConsumedPackedA a) (hrA : 0<r) (hb : 0<b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb) (E : Fin p≃(Fin k→Fin g×Bool)) (kPos : 0<k)
    (zero entry : Fin q) (high : Fin (2*TexPreparedChildA r a)→Bool)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (epochStart row s K SB : Nat)
    (A1 Bp : Int)
    (c : Configuration q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (ownsA ownsB writesA writesB : Int→Prop)
    (atMode : c.state=(if s=0 then zero else entry)) (atA : c.headA=A1) (atB : c.headB=Bp)
    (header : ∀ i<s,let w:=c.tapeB (Bp+Int.ofNat i)
      let headWord:=unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerLowBit (texHeaderFlags hd headWord)=decide (i=0) ∧
      rulerHighBit (texHeaderFlags hd headWord)=decide (i+1=s))
    (unitGate : s=0→texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) (c.tapeB Bp)=false ∧
      high (c.tapeA A1)=true)
    (recordOwn : ∀ i<4*2^s+1,ownsB (Bp+Int.ofNat s+Int.ofNat i))
    (columns : ∀ i<4*2^s+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg E (c.tapeB (Bp+Int.ofNat s+Int.ofNat i)) j =
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*2^s)),decide (i=2*2^s)))
    (sourceDate : cursor=epochStart+row*2^s) (clockCredit : cursor≤ordinal+1)
    (available : ∀ i<2^s,∃ cmd,source (cursor+i)=some cmd)
    (grantA : ∀ z,A1≤z→z<A1+Int.ofNat (K*2^s)→ ownsA z∧writesA z)
    (grantB : ∀ z,Bp≤z→z<Bp+Int.ofNat (SB*2^s)→ ownsB z∧writesB z) :
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
      A1 Bp c logical ordinal cursor ownsA ownsB writesA writesB := by
  intro base U V token first last
  let j0 : Fin k:=⟨0,kPos⟩
  have fields (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (j : Fin k) :=
    texActualSelectedFullReaderColumnMaterial hA hrA hb hp hd hr hg raw E w j
  have selectedHeader : ∀ i<s,let w:=c.tapeB (Bp+Int.ofNat i)
      token w=true ∧ first w=decide (i=0) ∧ last w=decide (i+1=s) := by
    intro i hi
    let w:=c.tapeB (Bp+Int.ofNat i)
    have f:=fields w j0
    have H:=header i hi
    exact ⟨f.2.2.1.trans H.1,f.2.2.2.1.trans H.2.1,f.2.2.2.2.trans H.2.2⟩
  have count : unaryCountHeader U c.tapeB Bp s := selectedHeader
  have i1 : TexStationaryParentI1 U V c A1 Bp s (2^s) logical.data logical.head ownsB := by
    refine ⟨atA,atB,count,recordOwn,?_⟩
    intro i hi j
    let w:=c.tapeB (Bp+Int.ofNat s+Int.ofNat i)
    have f:=fields w j
    have h:=columns i hi j
    exact ⟨f.1.trans (congrArg Prod.fst h),f.2.1.trans (congrArg Prod.snd h)⟩
  refine ⟨atMode,i1,selectedHeader,?_,sourceDate,clockCredit,available,grantA,grantB⟩
  intro hz
  have f:=fields (c.tapeB Bp) j0
  exact ⟨f.2.2.1.trans (unitGate hz).1,(unitGate hz).2⟩

end TwoTapes.Physical.Preparation
