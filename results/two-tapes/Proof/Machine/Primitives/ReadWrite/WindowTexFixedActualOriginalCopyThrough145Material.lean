module
public import WindowTexFixedConcreteSecondCopyGateTo139Consumer
public import WindowTexFixedConcreteCopyDoneTo143ResetConsumer
public import WindowTexModernOriginalHeaderExitGraft

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual fixed native short-ruler copy, unequal head-free reset
of the same measured short lengths, and true physical original
header exit. No placement or local W layout is assumed or executed.
The measured first q145 lands at header end; A returns to its true
origin with both long and short rulers and authored width held. -/
theorem texFixedActualOriginalCopyThrough145 {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table 138 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (c : Configuration 138 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (cut s L m : Nat) (positiveS : 0<s) (positiveM : 0<m) (_fit : m≤L)
    (hit : literalSecondCopyGate (run old c cut).state)
    (earlier : ∀ t<cut,¬literalSecondCopyGate (run old c t).state)
    (ownsA ownsB scratchA _scratchB : Int → Prop) :
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let shortLoA := fun w=>rulerLowBit (unitRulerBits (P.readA w))
    let shortHiA := fun w=>rulerHighBit (unitRulerBits (P.readA w))
    let shortLoB := fun w=>rulerLowBit (unitRulerBits (P.readB w))
    let longLo := fun w : Fin (TexFixedSecondFullA r a)=>
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))
    let longHi := fun w : Fin (TexFixedSecondFullA r a)=>
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))
    let lastB := fun w : Fin (TexFixedSecondFullB p b)=>
      (texChildHeaderPackedWriter hbody).last (unitRulerOld hret w)
    let copy := texFixedSecondLiftBank P
      (unaryShortStageOnATable a (UnitRulerB b) ha0 (consumedInnerPositive b hb0))
    let T140 := phaseSpliceWhenTable old copy literalSecondCopyGate (0 : Fin 2)
    let T144 := phaseSpliceTable T140 (unaryShortTwoRewindTable shortLoA shortLoB)
      (phaseSpliceNewMode 138 (1 : Fin 2)) (0 : Fin 4)
    let T146 := phaseSpliceTable T144 (unaryBHeaderExitTable (a:=TexFixedSecondFullA r a) lastB)
      (phaseSpliceNewMode 140 (3 : Fin 4)) (0 : Fin 2)
    let seed140 := phaseSpliceOldCfg 2 c
    let seed144 := phaseSpliceOldCfg 4 seed140
    let seed146 := phaseSpliceOldCfg 2 seed144
    let R := run T146 seed146
    let x := run old c cut
    let copyCut := cut+m
    let resetCut := copyCut+(m+m)
    let paid := resetCut+s
    (∀ i<m,let w:=P.readB (x.tapeB (x.headB+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ i<L,let w:=x.tapeA (x.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L)) →
    (∀ i<s,lastB (x.tapeB (x.headB+Int.ofNat i))=decide (i+1=s)) →
    (∀ i<m,ownsA (x.headA+Int.ofNat i) ∧ scratchA (x.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (x.headB+Int.ofNat i)) →
    ownsA x.headA → (∀ i≤s,ownsB (x.headB+Int.ofNat i)) →
    let out := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 144 (1 : Fin 2)) ∧
    out.state=phaseSpliceNewMode 144 (1 : Fin 2) ∧
    out.headA=x.headA ∧ out.headB=x.headB+Int.ofNat s ∧ out.tapeB=x.tapeB ∧
    (∀ i<L,let w:=out.tapeA (out.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L)) ∧
    (∀ i<m,let w:=out.tapeA (out.headA+Int.ofNat i)
      shortLoA w=decide (i=0) ∧ shortHiA w=decide (i+1=m)) ∧
    (∀ z,unitRulerOld ha0 (P.readA (out.tapeA z))=unitRulerOld ha0 (P.readA (x.tapeA z))) ∧
    (∀ z,unitRulerBits (texPreparedChildRawA hA hr (out.tapeA z))=
      unitRulerBits (texPreparedChildRawA hA hr (x.tapeA z))) := by
  intro P shortLoA shortHiA shortLoB longLo longHi lastB copy T140 T144 T146
    seed140 seed144 seed146 R x copyCut resetCut paid chart long headerChart copyGrant readB aRead headerLease out
  obtain ⟨firstCopy,hitCopy,headA,headB,heldB,ink,longHeld,widthHeld⟩ :=
    texFixedConcreteSecondCopyGateTo139Consumer ha0 hb0 ha hb hA hr hp hB hbody hret
      old c cut m positiveM hit earlier ownsA ownsB scratchA chart copyGrant readB
  let y := run T140 seed140 copyCut
  have stopA (i : Nat) (hi : i<m) : shortLoA (y.tapeA (x.headA+Int.ofNat i))=decide (i=0) :=
    (congrArg rulerLowBit (ink i hi)).trans (rulerTwoBitsRead (decide (i=0)) (decide (i+1=m))).1
  have stopB (i : Nat) (hi : i<m) : shortLoB (y.tapeB (x.headB+Int.ofNat i))=decide (i=0) := by
    rw [heldB]
    exact (chart i hi).1
  obtain ⟨firstReset,atReset⟩ :=
    texFixedConcreteCopyDoneTo143ResetConsumer ha hb hA hr hp hB hbody hret T140 seed140
      copyCut m x.headA x.headB positiveM hitCopy firstCopy ownsA ownsB
      headA headB stopA stopB (fun i hi=>(copyGrant i hi).1) readB
  let z := run T144 seed144 resetCut
  have pose : z=⟨phaseSpliceNewMode 140 (3 : Fin 4),y.tapeA,x.tapeB,x.headA,x.headB⟩ := by
    change z=⟨phaseSpliceNewMode 140 (3 : Fin 4),y.tapeA,y.tapeB,x.headA,x.headB⟩ at atReset
    rw [heldB] at atReset
    exact atReset
  have hitReset : z.state=phaseSpliceNewMode 140 (3 : Fin 4) := by rw [pose]
  have oldHeader (i : Nat) (hi : i<s) : lastB (z.tapeB (z.headB+Int.ofNat i))=decide (i+1=s) := by
    rw [pose]
    exact headerChart i hi
  have longZ (i : Nat) (hi : i<L) :
      longLo (z.tapeA (z.headA+Int.ofNat i))=decide (i=0) ∧
      longHi (z.tapeA (z.headA+Int.ofNat i))=decide (i+1=L) := by
    rw [pose]
    obtain ⟨lo,high⟩ := long i hi
    exact ⟨(congrArg rulerLowBit (longHeld (x.headA+Int.ofNat i))).trans lo,
      (congrArg rulerHighBit (longHeld (x.headA+Int.ofNat i))).trans high⟩
  have shortZ (i : Nat) (hi : i<m) :
      shortLoA (z.tapeA (z.headA+Int.ofNat i))=decide (i=0) ∧
      shortHiA (z.tapeA (z.headA+Int.ofNat i))=decide (i+1=m) := by
    rw [pose]
    have facts := rulerTwoBitsRead (decide (i=0)) (decide (i+1=m))
    exact ⟨(congrArg rulerLowBit (ink i hi)).trans facts.1,
      (congrArg rulerHighBit (ink i hi)).trans facts.2⟩
  have poseRun : run T144 seed144 resetCut=⟨phaseSpliceNewMode 140 (3 : Fin 4),y.tapeA,x.tapeB,x.headA,x.headB⟩ := pose
  obtain ⟨_,first,hitH,hA0,hB0,heldA0,heldB0,_⟩ :=
    texModernOriginalHeaderExitGraftPaid T144 seed144 resetCut (phaseSpliceNewMode 140 (3 : Fin 4))
      s positiveS lastB hitReset firstReset oldHeader ownsA ownsB
      (by rw [poseRun]; exact aRead) (fun i hi=>by rw [poseRun]; exact headerLease i hi)
  have homeA : out.headA=x.headA := by rw [hA0,poseRun]
  have homeB : out.headB=x.headB+Int.ofNat s := by rw [hB0,poseRun]
  have tapeB : out.tapeB=x.tapeB := by rw [heldB0,poseRun]
  refine ⟨first,hitH,homeA,homeB,tapeB,?_,?_,?_,?_⟩
  · intro i hi
    rw [hA0,heldA0]
    exact longZ i hi
  · intro i hi
    rw [hA0,heldA0]
    exact shortZ i hi
  · intro w
    rw [heldA0,poseRun]
    exact widthHeld w
  · intro w
    rw [heldA0,poseRun]
    exact longHeld w

end TwoTapes.Physical.Preparation
