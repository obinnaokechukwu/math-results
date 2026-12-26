module
public import WindowTexPreparedBankCountView
public import WindowTexPreparedLiftSixBankLiteralLease
public import WindowTexPreparedLiftSixBankProtectedViews

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The B view used by the actual positive child scheduler keeps the
deposited payload and authored header exactly. The raw count/ruler
word is not a component of this decoded view. -/
theorem texPreparedBankKeepBReplace {a b r p pa pb : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (raw : UnaryCountCodec (ConsumedPackedA a) b pa pb)
    (w : Fin (TexPreparedChildB p b)) (v : Fin b) :
    let C := texPreparedBankCountCodec hA hr hb hp hbody hret raw
    C.keepB (texPreparedChildReplaceRawB hb hp hbody hret w v)=C.keepB w := by
  intro C
  let nested := texNestedChildCountCodec (texPreparedAChildCountCodec hA hr raw) hb hp
  let old := unitRulerOld hret w
  let updated := unitRulerOld hret (texPreparedChildReplaceRawB hb hp hbody hret w v)
  obtain ⟨_,data,_,_,flags,token,_⟩ := texPreparedChildReplaceRawBBankFields hb hp hbody hret w v
  change texHeaderCountView nested hbody updated=texHeaderCountView nested hbody old
  unfold texHeaderCountView
  have samePayload : nested.keepB (texHeaderBody hbody updated)=nested.keepB (texHeaderBody hbody old) := data
  rw [samePayload,flags,token]

/-- Lift the verified raw bank law to the literal protected physical
banks. The inherited count word and raw A data come from the checked
projection; B's header/data come from the checked protected view;
the whole-cell write grant uses prefix-wide raw holds, not an
injectivity claim for the raw projection. -/
theorem texPreparedLiftedLocalBankLaw {a b r p pa pb : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    {raw : UnaryCountCodec (ConsumedPackedA a) b pa pb}
    (V : UnaryCountRulerView raw) (ab ba : Table 6 (ConsumedPackedA a) b)
    (banks : unaryCountLocalBankLaw V ab ba) :
    unaryCountLocalBankLaw (texPreparedBankRulerView hA hr hb hp hbody hret V)
      (texPreparedLiftSixBank hA hr hb hp hbody hret ab)
      (texPreparedLiftSixBank hA hr hb hp hbody hret ba) := by
  intro onA h c positive entry chart ownsA ownsB scratchA scratchB grantA grantB write
  let C := texPreparedBankCountCodec hA hr hb hp hbody hret raw
  let W := texPreparedBankRulerView hA hr hb hp hbody hret V
  let bank := if onA then ab else ba
  let lift := texPreparedLiftSixBank hA hr hb hp hbody hret bank
  let project := texPreparedProjectSixBank hA hr hb hp hbody hret
  let u := project c
  let Q := run bank u
  let R := run lift c
  let n := unaryCountDoubleTicks h
  have changeTable : (if onA then texPreparedLiftSixBank hA hr hb hp hbody hret ab
      else texPreparedLiftSixBank hA hr hb hp hbody hret ba)=lift := by
    cases onA <;> rfl
  dsimp only
  rw [changeTable]
  have chartRaw : unaryCountRulerPresent V onA h u.headA u.headB u.tapeA u.tapeB := by
    cases onA <;> exact chart
  obtain ⟨early,frames,done,atA,atB,lastChart⟩ :=
    banks onA h u positive entry chartRaw ownsA ownsB scratchA scratchB grantA grantB write
  have coupled (t : Nat) : project (R t)=Q t :=
    texPreparedLiftSixBankProjection hA hr hb hp hbody hret bank c t
  have states (t : Nat) : (R t).state=(Q t).state :=
    congrArg (fun x : Configuration 6 (ConsumedPackedA a) b => x.state) (coupled t)
  have headA (t : Nat) : (R t).headA=(Q t).headA :=
    congrArg (fun x : Configuration 6 (ConsumedPackedA a) b => x.headA) (coupled t)
  have headB (t : Nat) : (R t).headB=(Q t).headB :=
    congrArg (fun x : Configuration 6 (ConsumedPackedA a) b => x.headB) (coupled t)
  have protectedViewLaw := texPreparedLiftSixBankPreservesProtectedViews hA hr hb hp hbody hret bank c
    (stationarySlotPayload (by decide : 0<2)) C.keepB
    (fun w v => (texPreparedChildReplaceRawAFields hA hr w v).2.1)
    (texPreparedBankKeepBReplace hA hr hb hp hbody hret raw)
  refine ⟨fun t cap hits => early t cap ((states t).symm.trans hits),?_,
    (states n).trans done,(headA n).trans atA,(headB n).trans atB,?_⟩
  · intro t cap
    obtain ⟨⟨i,hi,ha⟩,⟨j,hj,hb'⟩,rawA,_,rawCount,rawWriteA,rawWriteB⟩ := frames t cap
    refine ⟨⟨i,hi,(headA t).trans ha⟩,⟨j,hj,(headB t).trans hb'⟩,
      ?_,fun z => (protectedViewLaw t z).2,?_,?_,?_⟩
    · intro z
      change raw.keepA ((project (R t)).tapeA z)=raw.keepA (u.tapeA z)
      rw [coupled]
      exact rawA z
    · intro z
      change raw.consumed ((project (R t)).tapeB z)=raw.consumed (u.tapeB z)
      rw [coupled]
      exact rawCount z
    · intro z changed
      by_contra noGrant
      have rawHeld (i : Nat) (bound : i≤n) : (Q i).tapeA z=(Q 0).tapeA z := by
        by_contra hneq
        exact noGrant ((frames i bound).2.2.2.2.2.1 z hneq)
      exact changed ((texPreparedLiftSixBankRawHeldPhysicalHeld hA hr hb hp hbody hret bank c n z).1 rawHeld t cap)
    · intro z changed
      by_contra noGrant
      have rawHeld (i : Nat) (bound : i≤n) : (Q i).tapeB z=(Q 0).tapeB z := by
        by_contra hneq
        exact noGrant ((frames i bound).2.2.2.2.2.2 z hneq)
      exact changed ((texPreparedLiftSixBankRawHeldPhysicalHeld hA hr hb hp hbody hret bank c n z).2 rawHeld t cap)
  · have outRaw : unaryCountRulerPresent V (!onA) (2*h) u.headA u.headB
        (project (R n)).tapeA (project (R n)).tapeB := by
      rw [coupled]
      exact lastChart
    change unaryCountRulerPresent W (!onA) (2*h) c.headA c.headB (R n).tapeA (R n).tapeB
    cases onA <;> exact outRaw

/-- Exact original packed AB and reflected BA, on the concrete prepared
child ABI. Both are literal finite row banks, not selected by a witness
for desired later outer behaviour. -/
theorem texPreparedActualPackedABBA {a b r p : Nat}
    (ha : 0<a) (hb : 0<b) (hr : 0<r) (hp : 0<p)
    (hA : 0<ConsumedPackedA a) (hB : 0<ConsumedPackedB b)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB b)))))
    (token first last : Fin b → Bool) :
    let V := texConsumedPackedOuterRulerView ha hb token first last
    let ab := rulerDoubleTable (consumedPackedAB a b ha hb)
    let ba := rulerSwapTable (rulerDoubleTable (consumedPackedBA a b ha hb))
    unaryCountLocalBankLaw (texPreparedBankRulerView hA hr hB hp hbody hret V)
      (texPreparedLiftSixBank hA hr hB hp hbody hret ab)
      (texPreparedLiftSixBank hA hr hB hp hbody hret ba) := by
  intro V ab ba
  exact texPreparedLiftedLocalBankLaw hA hr hB hp hbody hret V ab ba
    (texConsumedPackedRawLocalBankLaw ha hb token first last)

end TwoTapes.Physical.Preparation
