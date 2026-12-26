module
public import WindowTexChildHeaderFixedDecoderAbi
public import WindowUnaryStationarySourceDrivenCopy
public import WindowTexStationaryParentI1LiteralFirstDirectStage

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Under the endpoint and copied-record digits, the independently
authored record-left guide remains a genuine UnitRuler digit. -/
def texNestedGuideBody {b p : Nat} (hb : 0<b) (hp : 0<p)
    (w : Fin (2*(p*(UnitRulerB b)))) : Fin b :=
  unitRulerOld hb (stationaryTaggedSlotOld hp w)

def texNestedReplaceRawBody {b p : Nat} (hb : 0<b) (hp : 0<p)
    (w : Fin (2*(p*(UnitRulerB b)))) (new : Fin b) : Fin (2*(p*(UnitRulerB b))) :=
  stationarySlotWord (stationaryTaggedSlotLast w)
    (stationarySlotWord (stationaryTaggedSlotData hp w)
      (unitRulerPack hb new (unitRulerBits (stationaryTaggedSlotOld hp w))))

theorem texNestedReplaceRawBodyFields {b p : Nat} (hb : 0<b) (hp : 0<p)
    (w : Fin (2*(p*(UnitRulerB b)))) (new : Fin b) :
    let y := texNestedReplaceRawBody hb hp w new
    texNestedGuideBody hb hp y=new ∧
    stationaryTaggedSlotData hp y=stationaryTaggedSlotData hp w ∧
    stationaryTaggedSlotLast y=stationaryTaggedSlotLast w ∧
    unitRulerBits (stationaryTaggedSlotOld hp y)=unitRulerBits (stationaryTaggedSlotOld hp w) := by
  intro y
  let g := unitRulerPack hb new (unitRulerBits (stationaryTaggedSlotOld hp w))
  let inWord := stationarySlotWord (stationaryTaggedSlotData hp w) g
  have under : stationarySlotOld (by decide : 0<2) y=inWord :=
    stationarySlotOld_word (by decide : 0<2) _ _
  have inner : stationaryTaggedSlotOld hp y=g := by
    change stationarySlotOld hp (stationarySlotOld (by decide : 0<2) y)=g
    rw [under]
    exact stationarySlotOld_word hp _ _
  refine ⟨?_,?_,stationarySlotPayload_word (by decide : 0<2) _ _,?_⟩
  · change unitRulerOld hb (stationaryTaggedSlotOld hp y)=new
    rw [inner]
    exact (unitRulerPackFields hb _ _).1
  · change stationarySlotPayload hp (stationarySlotOld (by decide : 0<2) y)=_
    rw [under]
    exact stationarySlotPayload_word hp _ _
  · rw [inner]
    exact (unitRulerPackFields hb _ _).2

/-- This is the actual child scalar counter interface, not a generic
arbitrary record reader: payload is the physical digit written by the
nested deposit, and counter writes act solely on the inherited raw
counter plane below guide, record, and endpoint. Header selectors
here are shadowed by the independent authored header layers. -/
def texNestedChildCountCodec {a b pa pb p : Nat} (U : UnaryCountCodec a b pa pb)
    (hb : 0<b) (hp : 0<p) : UnaryCountCodec a (2*(p*(UnitRulerB b))) pa p where
  keepA := U.keepA
  keepB := stationaryTaggedSlotData hp
  token := fun _ => false
  first := fun _ => false
  last := fun _ => false
  consumed w := U.consumed (texNestedGuideBody hb hp w)
  putCount w v := texNestedReplaceRawBody hb hp w (U.putCount (texNestedGuideBody hb hp w) v)
  countRead w v :=
    (congrArg U.consumed (texNestedReplaceRawBodyFields hb hp w _).1).trans (U.countRead _ v)
  countKeep w _ := (texNestedReplaceRawBodyFields hb hp w _).2.1
  singleA := U.singleA
  singleB w := texNestedReplaceRawBody hb hp w (U.singleB (texNestedGuideBody hb hp w))
  seedKeepA := U.seedKeepA
  seedKeepB w := (texNestedReplaceRawBodyFields hb hp w _).2.1
  seedCount w :=
    (congrArg U.consumed (texNestedReplaceRawBodyFields hb hp w _).1).trans (U.seedCount _)

/-- For the fixed authored header decoder, mathematical symbols/marks
are still read from the underlying deposited slot, not the metadata. -/
def texNestedChildRecordView {p k gamma : Nat} (hp : 0<p)
    (V : TexStationaryRecordView p k gamma) : TexStationaryRecordView (TexChildHeaderAlphabet p) k gamma where
  symbol w j := V.symbol (texHeaderBody hp w) j
  marked w j := V.marked (texHeaderBody hp w) j

theorem texNestedChildAuthenticRecordDecode {a b pa pb p : Nat} (U : UnaryCountCodec a b pa pb)
    (hb : 0<b) (hp : 0<p) (hbody : 0<2*(p*(UnitRulerB b)))
    (w : Fin (TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))) :
    texHeaderBody hp ((texHeaderUnaryCountCodec (texNestedChildCountCodec U hb hp) hbody).keepB w)=
      stationaryTaggedSlotData hp (texHeaderBody hbody w) :=
  (texHeaderCountViewFields (texNestedChildCountCodec U hb hp) hbody w).1

/-- Genuine child entrance contract, from the parent I1 reads transported
by the physically paid first direct deposit and the actually authored
header. `deposited` is exactly the equation exported by the installed
A-stage/B-deposit chain; it is not an arbitrary intended child word. -/
theorem texNestedChildEntranceFromActualDeposit {q q' aa aP bP paP p a b pa k gamma : Nat}
    (Uparent : UnaryCountCodec aP bP paP p) (V : TexStationaryRecordView p k gamma)
    (parent : Configuration q aa bP) (Ap Bp : Int) (s L : Nat)
    (symbols : Fin k → Int → Fin gamma) (heads : Fin k → Int)
    (ownsParent ownsChild : Int → Prop)
    (orig : TexStationaryParentI1 Uparent V parent Ap Bp s L symbols heads ownsParent)
    (U : UnaryCountCodec a b pa p) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (child : Configuration q' a (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))))
    (Afirst Bc : Int) (e m : Nat) (fit : m≤L)
    (atA : child.headA=Afirst) (atB : child.headB=Bc)
    (authored : ∀ j<e, let H := texChildHeaderPackedWriter hbody
      let w := child.tapeB (unaryCountAddress Bc j)
      H.token w=true ∧ H.first w=decide (j=0) ∧ H.last w=decide (j+1=e))
    (recordsLease : ∀ i<4*m+1, ownsChild (unaryCountAddress (unaryCountAddress Bc e) i))
    (deposited : ∀ i<4*m+1,
      stationaryTaggedSlotData hp (texHeaderBody hbody
        (child.tapeB (unaryCountAddress (unaryCountAddress Bc e) i)))=
      Uparent.keepB (parent.tapeB (unaryCountAddress (unaryCountAddress Bp s) (2*L-2*m+i)))) :
    TexStationaryParentI1 (texHeaderUnaryCountCodec (texNestedChildCountCodec U hb hp) hbody)
      (texNestedChildRecordView hp V) child Afirst Bc e m symbols heads ownsChild := by
  refine ⟨atA,atB,?_,recordsLease,?_⟩
  · exact texHeaderAuthoredChartIsDecoderValid (texNestedChildCountCodec U hb hp) hbody
      child.tapeB Bc e authored
  · intro i hi j
    let z := child.tapeB (unaryCountAddress (unaryCountAddress Bc e) i)
    let decode := (texHeaderUnaryCountCodec (texNestedChildCountCodec U hb hp) hbody).keepB
    change V.symbol (texHeaderBody hp (decode z)) j=
        symbols j (heads j+Int.ofNat i-Int.ofNat (2*m)) ∧
      V.marked (texHeaderBody hp (decode z)) j=decide (i=2*m)
    rw [show texHeaderBody hp (decode z)=stationaryTaggedSlotData hp (texHeaderBody hbody z) from
      texNestedChildAuthenticRecordDecode U hb hp hbody z]
    have observed : stationaryTaggedSlotData hp (texHeaderBody hbody z)=
        Uparent.keepB (parent.tapeB (unaryCountAddress (unaryCountAddress Bp s) (2*L-2*m+i))) := deposited i hi
    rw [observed]
    obtain ⟨inside,mark⟩ := texFirstDirectRecordColumn L m i fit hi
    have recenter : heads j+Int.ofNat (2*L-2*m+i)-Int.ofNat (2*L)=
        heads j+Int.ofNat i-Int.ofNat (2*m) := by
      have balanceNat : (2*L-2*m+i)+2*m=2*L+i := by omega
      have castLeft : Int.ofNat ((2*L-2*m+i)+2*m)=
          Int.ofNat (2*L-2*m+i)+Int.ofNat (2*m) := Int.natCast_add _ _
      have castRight : Int.ofNat (2*L+i)=
          Int.ofNat (2*L)+Int.ofNat i := Int.natCast_add _ _
      have balanceInt : Int.ofNat (2*L-2*m+i)+Int.ofNat (2*m)=
          Int.ofNat (2*L)+Int.ofNat i :=
        castLeft.symm.trans ((congrArg Int.ofNat balanceNat).trans castRight)
      omega
    have original := orig.columns (2*L-2*m+i) inside j
    refine ⟨original.1.trans (congrArg (symbols j) recenter),original.2.trans ?_⟩
    by_cases hit : i=2*m
    · have oldHit := mark.mpr hit
      have left : decide (2*L-2*m+i=2*L)=true := by simp [oldHit]
      have right : decide (i=2*m)=true := by simp [hit]
      exact left.trans right.symm
    · have oldMiss : ¬(2*L-2*m+i=2*L) := fun h => hit (mark.mp h)
      have left : decide (2*L-2*m+i=2*L)=false := by simp [oldMiss]
      have right : decide (i=2*m)=false := by simp [hit]
      exact left.trans right.symm

end TwoTapes.Physical.Preparation
