module
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualStrictChildSourceIntervalMaterial
public import WindowTexShortScaleArithmetic
public import WindowUnaryConsumedScheduleClock
public import WindowTexOriginalActualNestedFrameSpace
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.Schedule TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Exact original countdown/ruler scale on the physical controller
and the logical uniform schedule. -/
theorem texActualPhysicalShortScaleMatchesScheduleMaterial (s : Nat) :
    texShortScale s=decrement s ∧ texShortExponent s=s-decrement s ∧
    2^texShortScale s=arity s := by
  have same : texShortScale s=decrement s := by
    unfold texShortScale decrement
    rw [Nat.log2_eq_log_two]
  exact ⟨same,congrArg (fun x=>s-x) same,congrArg (fun x=>2^x) same⟩

/-- The actual child has reached its producing entry on the same selected
physical carrier. Its raw authored header and centered record are supplied
by the measured ingress; the caller's original input supplies the actual
leases and contiguous source. The nested geometry and actual ordinal/cursor
derive the strict induction input, not another selected run. -/
theorem texActualSelectedStrictChildInputFromReachedColumnsMaterial
    {q a b r p pa pb h k g : Nat}
    (hA : 0<ConsumedPackedA a) (hrA : 0<r) (hb : 0<b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb) (E : Fin p≃(Fin k→Fin g×Bool)) (kPos : 0<k)
    (zero entry : Fin q) (high : Fin (2*TexPreparedChildA r a)→Bool)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (epochStart row s j K n : Nat) (positive : 0<s) (live : j<arity s) (kRoom : 8≤K)
    (A1 Bp Aj Bc : Int)
    (parent child : Configuration q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (parentLogical childLogical : TexActualVirtualRecordMaterial k g)
    (ordinal cursor childOrdinal childCursor : Nat)
    (ownsA ownsB writesA writesB : Int→Prop) :
    let base:=texPreparedBankCountCodec hA hrA hb hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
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
    (∀ i<e,let w:=child.tapeB (Bc+Int.ofNat i)
      let headWord:=unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerLowBit (texHeaderFlags hd headWord)=decide (i=0) ∧
      rulerHighBit (texHeaderFlags hd headWord)=decide (i+1=e)) →
    (e=0→texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) (child.tapeB Bc)=false ∧
      high (child.tapeA Aj)=true) →
    (∀ i<4*m+1,∀ l : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg E (child.tapeB (Bc+Int.ofNat e+Int.ofNat i)) l=
      (childLogical.data l (childLogical.head l+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) →
    childCursor=cursor+j*m → childOrdinal=ordinal+j*m →
    e<s ∧ (ownsB (Bc-1)∧writesB (Bc-1)) ∧
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart (row*arity s+j) e K SB
      Aj Bc child childLogical childOrdinal childCursor ownsA ownsB writesA writesB := by
  intro base U V token first last e m L SB input bLayout aLayout mode atA atB header unitGate columns arriveCursor arriveOrdinal
  have scale := texActualPhysicalShortScaleMatchesScheduleMaterial s
  obtain ⟨strict,_,width,_⟩:=texActualStrictChildScaleAndDateMaterial s row j epochStart positive
  have exponent : e=s-decrement s := scale.2.1
  have eStrict : e<s := by rw [exponent]; exact strict
  have widthEq : L=arity s*m := by
    change 2^s=arity s*2^e
    rw [exponent]
    exact width.symm
  have arityTwo : 2≤arity s := by
    have pos : 1≤decrement s := decrement_at_least (by omega) (by omega)
    change 2^1≤2^decrement s
    exact Nat.pow_le_pow_right (by decide : 0<2) pos
  obtain ⟨aLo,aHi,bLo,bHi,_,_,_⟩:=texOriginalActualNestedFrameSpace A1 Bp Bc Aj
    s L m (arity s) j K n (Nat.two_pow_pos _) arityTwo widthEq (unaryCountSizeBound s) live kRoom bLayout aLayout
  obtain ⟨grantA,grantB,caller⟩:=texOriginalActualNestedFrameGrants A1 Bp Aj Bc L m K SB
    ⟨aLo,aHi⟩ ⟨bLo,bHi⟩ ownsA ownsB writesA writesB input.2.2.2.2.2.2.2.1 input.2.2.2.2.2.2.2.2
  obtain ⟨date,credit,available⟩:=texOriginalActualNestedSourceInterval source epochStart row (arity s) L m j
    cursor ordinal childCursor childOrdinal widthEq live input.2.2.2.2.1 input.2.2.2.2.2.1
      arriveCursor arriveOrdinal input.2.2.2.2.2.2.1
  have recordOwn : ∀ i<4*m+1,ownsB (Bc+Int.ofNat e+Int.ofNat i) := by
    intro i hi
    have eLe : e≤m := unaryCountSizeBound e
    have mPos : 0<m := Nat.two_pow_pos _
    have mRoom : 15*m≤SB*m := Nat.mul_le_mul_right _ (by dsimp [SB]; omega)
    have recordCap : e+i<SB*m := by omega
    have nonnegE : (0:Int)≤Int.ofNat e := Int.ofNat_le.mpr (Nat.zero_le e)
    have nonnegI : (0:Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le i)
    have cap : Int.ofNat (e+i)<Int.ofNat (SB*m) := Int.ofNat_lt.mpr recordCap
    have cast : Int.ofNat (e+i)=Int.ofNat e+Int.ofNat i := Int.natCast_add e i
    rw [cast] at cap
    exact (grantB _ (by omega) (by omega)).1
  refine ⟨eStrict,caller (Nat.two_pow_pos _) (by dsimp [SB]; omega),?_⟩
  exact texActualSelectedFrameInputOfRawColumnsMaterial hA hrA hb hp hd hr hg raw E kPos
    zero entry high source epochStart (row*arity s+j) e K SB Aj Bc child childLogical childOrdinal childCursor
    ownsA ownsB writesA writesB mode atA atB header unitGate recordOwn columns date credit available grantA grantB

end TwoTapes.Physical.Preparation
