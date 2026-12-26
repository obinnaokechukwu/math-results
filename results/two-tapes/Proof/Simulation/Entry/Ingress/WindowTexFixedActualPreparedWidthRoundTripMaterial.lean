module
public import WindowTexFixedActualWidthStageRoundTripMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Width preparation never reads the count codec's A projection:
only B header/shelf observations are used by the actual row table.
Reindex the unused A observer by identity without changing one B
word, test, setter, or actual physical transition. -/
def texWidthBOnlyCountCodecMaterial {a A b pa pb : Nat}
    (U : UnaryCountCodec A b pa pb) : UnaryCountCodec a b a pb where
  keepA := id
  keepB := U.keepB
  token := U.token
  first := U.first
  last := U.last
  consumed := U.consumed
  putCount := U.putCount
  countRead := U.countRead
  countKeep := U.countKeep
  singleA := id
  singleB := U.singleB
  seedKeepA _ := rfl
  seedKeepB := U.seedKeepB
  seedCount := U.seedCount

def texWidthBOnlyShortFieldsMaterial {a A b pa pb tag : Nat}
    {U : UnaryCountCodec A b pa pb} (S : LiteralShortCopyFields (p:=tag) U) :
    LiteralShortCopyFields (p:=tag) (texWidthBOnlyCountCodecMaterial (a:=a) U) where
  live := S.live
  first := S.first
  last := S.last
  keep := S.keep
  put := S.put
  wroteLive := S.wroteLive
  wroteFirst := S.wroteFirst
  wroteLast := S.wroteLast
  holdsHeader := S.holdsHeader
  holdsCount := S.holdsCount
  holdsKeep := S.holdsKeep

theorem texWidthBOnlyHeaderAndShelfMaterial {a A b pa pb tag : Nat}
    {U : UnaryCountCodec A b pa pb} (S : LiteralShortCopyFields (p:=tag) U)
    (tape : Int → Fin b) (B : Int) (s e : Nat) :
    unaryCountHeader (texWidthBOnlyCountCodecMaterial (a:=a) U) tape B s =
      unaryCountHeader U tape B s ∧
    literalShortExtent (texWidthBOnlyShortFieldsMaterial (a:=a) S) B tape e =
      literalShortExtent S B tape e := ⟨rfl,rfl⟩

/-- Same exact actual native 93 scan and two read-only return banks.
The B observations are the original prepared header and short shelf,
with the unused A codec type reindexed only for the 93 theorem. -/
def texFixedActualPreparedWidthRoundTripBankMaterial {a A b pa pb tag r : Nat}
    (ha0 : 0<a) (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    {U : UnaryCountCodec A b pa pb} (S : LiteralShortCopyFields (p:=tag) U) :
    Table 8 (TexFixedSecondFullA r (UnitRulerB a)) b :=
  phaseSpliceTable (texFixedActualWidthStageTableMaterial ha0 hw ha hA hr
      (texWidthBOnlyShortFieldsMaterial (a:=a) S))
    (unaryShortTwoRewindTable
      (fun x => rulerLowBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr x)))
      (fun y => U.first (U.keepB y))) (3 : Fin 4) (0 : Fin 4)

/-- Actual same-table paid return of the concrete width bank on the
prepared carrier, not a measurement of a hypothetical old table. -/
theorem texFixedActualPreparedWidthStageThroughPaidRoundTripMaterial {a A b pa pb tag r : Nat}
    (ha0 : 0<a) (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    {U : UnaryCountCodec A b pa pb} (S : LiteralShortCopyFields (p:=tag) U)
    (s e : Nat) (positive : 0<e) (strict : e<s)
    (c : Configuration 4 (TexFixedSecondFullA r (UnitRulerB a)) b) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s)
    (short : literalShortExtent S c.headB c.tapeB e)
    (ownsA ownsB stage : Int → Prop)
    (read : ∀ i<s, ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<s-e, ownsA (unaryCountAddress c.headA i) ∧ stage (unaryCountAddress c.headA i)) :
    let u := s-e
    let readA := texFixedActualOriginalWidthRead hw ha hA hr
    let R := run (texFixedActualPreparedWidthRoundTripBankMaterial ha0 hw ha hA hr S) (phaseSpliceOldCfg 4 c)
    let duration := s+(u+s)
    let out := R duration
    duration≤3*s ∧
    (∀ t<duration, (R t).state≠phaseSpliceNewMode 4 (3 : Fin 4)) ∧
    out.state=phaseSpliceNewMode 4 (3 : Fin 4) ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    (∀ i<u, let z := unaryCountAddress c.headA i
      stage z ∧ rulerLowBit (unitRulerBits (readA (out.tapeA z)))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (readA (out.tapeA z)))=decide (i+1=u)) ∧
    (∀ z, unitRulerOld ha0 (readA (out.tapeA z))=unitRulerOld ha0 (readA (c.tapeA z))) ∧
    (∀ t≤duration, ∀ z, (∀ i<u, z≠unaryCountAddress c.headA i) →
      (R t).tapeA z=c.tapeA z) ∧
    (∀ t≤duration, ownsA (R t).headA ∧ ownsB (R t).headB ∧ (R t).tapeB=c.tapeB) ∧
    (∀ t≤duration, ∀ z,
      unitRulerBits (texFixedSecondARead ha hA hr ((R t).tapeA z))=
        unitRulerBits (texFixedSecondARead ha hA hr (c.tapeA z)) ∧
      unitRulerBits (texPreparedChildRawA hA hr ((R t).tapeA z))=
        unitRulerBits (texPreparedChildRawA hA hr (c.tapeA z))) := by
  exact texFixedActualWidthStageThroughPaidRoundTripMaterial ha0 hw ha hA hr
    (texWidthBOnlyShortFieldsMaterial (a:=a) S) s e positive strict c entry header short
    ownsA ownsB stage read write

end TwoTapes.Physical.Preparation
