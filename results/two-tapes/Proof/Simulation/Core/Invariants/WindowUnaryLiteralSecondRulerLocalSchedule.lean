module
public import WindowUnaryLiteralSecondRulerBanks
public import WindowUnaryCountLiteralSchedule
public import WindowUnaryLiteralMeasuredShortTrim

@[expose] public section
namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Precisely the physically authored short token and endpoint
observers, below an independently retained old outer ruler digit. -/
def literalSecondShortCodec {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (ha : 0<a) (hb : 0<b) (S : LiteralShortCopyFields (p := p) U) :
    UnaryCountCodec (ConsumedPackedA a) (ConsumedPackedB (UnitRulerB b)) a (UnitRulerB b) :=
  packedUnaryCount a (UnitRulerB b) ha (consumedInnerPositive b hb)
    (fun w => S.live (unitRulerOld hb w))
    (fun w => S.first (unitRulerOld hb w))
    (fun w => S.last (unitRulerOld hb w))

/-- The new scheduler sees the real old short extent through its
whole-word projection, including both coincident markers for e=1.
No new count value or new ruler tag is read by this conversion. -/
theorem literalSecondShortHeader {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (ha : 0<a) (hb : 0<b) (S : LiteralShortCopyFields (p := p) U)
    (physical : Int → Fin (ConsumedPackedB (UnitRulerB b))) (old : Int → Fin b)
    (B : Int) (e : Nat)
    (projection : ∀ z : Int, unitRulerOld hb (consumedPackedKeepB (consumedInnerPositive b hb) (physical z))=old z)
    (extent : literalShortExtent S B old e) :
    unaryCountHeader (literalSecondShortCodec ha hb S) physical B e := by
  intro i hi
  let z := unaryCountAddress B i
  change S.live (unitRulerOld hb (consumedPackedKeepB (consumedInnerPositive b hb) (physical z)))=true ∧
    S.first (unitRulerOld hb (consumedPackedKeepB (consumedInnerPositive b hb) (physical z)))=decide (i=0) ∧
    S.last (unitRulerOld hb (consumedPackedKeepB (consumedInnerPositive b hb) (physical z)))=decide (i+1=e)
  rw [projection]
  exact extent i hi

/-- The second finite bank uses the existing literal parity-scan
controller and actual doubling tables, with the new complete old
word below its two independent added B digits. -/
def literalSecondShortMachine {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (ha : 0<a) (hb : 0<b) (S : LiteralShortCopyFields (p := p) U) :
    Table 21 (ConsumedPackedA a) (ConsumedPackedB (UnitRulerB b)) :=
  unaryCountTable (literalSecondShortCodec ha hb S)
    (rulerDoubleTable (consumedPackedAB a (UnitRulerB b) ha (consumedInnerPositive b hb)))
    (rulerSwapTable (rulerDoubleTable (consumedPackedBA a (UnitRulerB b) ha (consumedInnerPositive b hb))))

/-- The views used by the second literal banks read only the two
new outer ruler bits. Both full original words and the independent
new consumed bit stay under the relevant protected bank view. -/
def literalSecondShortView {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (ha : 0<a) (hb : 0<b) (S : LiteralShortCopyFields (p := p) U) :
    UnaryCountRulerView (literalSecondShortCodec ha hb S) :=
  literalPackedRulerView a (UnitRulerB b) ha (consumedInnerPositive b hb)
    (fun w => S.live (unitRulerOld hb w))
    (fun w => S.first (unitRulerOld hb w))
    (fun w => S.last (unitRulerOld hb w))

/-- Run the actual short-role scheduler on its positive, physical
header. This invokes the literal checked packed Double/Swap law,
not a bank result supplied by the original caller. The whole old
words survive all ticks and the new ascending ruler ends on B. -/
theorem literalSecondRulerLocalSchedule {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (ha : 0<a) (hb : 0<b) (S : LiteralShortCopyFields (p := p) U)
    (e : Nat) (c : Configuration 21 (ConsumedPackedA a) (ConsumedPackedB (UnitRulerB b)))
    (positive : 0<e) (entry : c.state=0)
    (head : unaryCountHeader (literalSecondShortCodec ha hb S) c.tapeB c.headB e)
    (ownsA ownsB scratchA scratchB : Int → Prop)
    (frameA : ∀ i : Nat, i<2^e →
      ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i))
    (frameB : ∀ i : Nat, i<2^e →
      ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i))
    (headerScratch : ∀ i : Nat, i<e → scratchB (unaryCountAddress c.headB i)) :
    let W := literalSecondShortCodec ha hb S
    let V := literalSecondShortView ha hb S
    let R := run (literalSecondShortMachine ha hb S) c
    let n := unaryCountCompleteAt e
    let out := R n
    (∀ t : Nat, t<n → (R t).state≠9) ∧
    (∀ t : Nat, t≤n →
      (∃ i : Nat, i<2^e ∧ (R t).headA=unaryCountAddress c.headA i) ∧
      (∃ i : Nat, i<2^e ∧ (R t).headB=unaryCountAddress c.headB i) ∧
      (∀ z : Int, W.keepA ((R t).tapeA z)=W.keepA (c.tapeA z)) ∧
      (∀ z : Int, W.keepB ((R t).tapeB z)=W.keepB (c.tapeB z))) ∧
    out.state=9 ∧ out.headA=c.headA ∧ out.headB=c.headB ∧
    unaryCountHeader W out.tapeB c.headB e ∧ unaryCountProgress W out.tapeB c.headB e e ∧
    unaryCountRulerPresent V false (2^e) c.headA c.headB out.tapeA out.tapeB ∧ n≤12*2^e := by
  intro W V R n out
  let b0 := UnitRulerB b
  let w0 := consumedInnerPositive b hb
  let token (w : Fin b0) := S.live (unitRulerOld hb w)
  let first (w : Fin b0) := S.first (unitRulerOld hb w)
  let last (w : Fin b0) := S.last (unitRulerOld hb w)
  have banks := literalPackedPhysicalBanks a b0 ha w0 token first last
  have keep := literalPackedCountKeepsRuler a b0 ha w0 token first last
  obtain ⟨_,earlier,trace,mode,atA,atB,header,done,ruler,_,budget⟩ :=
    actualUnaryCountLiteralSchedule V _ _ banks e c positive entry head ownsA ownsB scratchA scratchB scratchB
      frameA frameB headerScratch (fun y v => (keep y v).1) (fun y v => (keep y v).2)
  exact ⟨earlier,trace,mode,atA,atB,header,done,ruler,budget⟩

end TwoTapes.Physical.Preparation
