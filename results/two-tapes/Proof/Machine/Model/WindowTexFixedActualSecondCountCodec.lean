module
public import WindowTexPreparedLiftSixBank
public import WindowTexPreparedInnerShortCopyFields

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

abbrev TexFixedSecondFullA (r a : Nat) := TexPreparedChildA r (ConsumedPackedA a)
abbrev TexFixedSecondFullB (p b : Nat) := TexPreparedChildB p (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))

/-- Ruler two lives in a preallocated lower field. Both interfaces
leave the first ruler/work planes and outer frame intact. The low two
raw projections now have exactly the old verified bank alphabets. -/
def texFixedSecondARead {r a : Nat} (ha : 0<ConsumedPackedA a)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r)
    (w : Fin (TexFixedSecondFullA r a)) : Fin (ConsumedPackedA a) :=
  unitRulerOld ha (texPreparedChildRawA hA hr w)

def texFixedSecondAReplace {r a : Nat} (ha : 0<ConsumedPackedA a)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r)
    (w : Fin (TexFixedSecondFullA r a)) (x : Fin (ConsumedPackedA a)) : Fin (TexFixedSecondFullA r a) :=
  texPreparedChildReplaceRawA hA hr w (unitRulerPack ha x (unitRulerBits (texPreparedChildRawA hA hr w)))

theorem texFixedSecondAReplaceRead {r a : Nat} (ha : 0<ConsumedPackedA a)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r)
    (w : Fin (TexFixedSecondFullA r a)) (x : Fin (ConsumedPackedA a)) :
    texFixedSecondARead ha hA hr (texFixedSecondAReplace ha hA hr w x)=x := by
  unfold texFixedSecondARead texFixedSecondAReplace
  rw [(texPreparedChildReplaceRawAFields hA hr w _).1]
  exact (unitRulerPackFields ha x _).1

def texFixedSecondBRead {p b : Nat} (hb : 0<ConsumedPackedB b) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) : Fin (ConsumedPackedB b) :=
  let hs := unaryShortShelfInnerPositive _ (unaryShortShelfInnerPositive _ hb)
  let stripe := consumedPackedKeepB (consumedInnerPositive _ hs) (texPreparedChildRawB hB hp hbody hret w)
  unaryShortShelfOld hb (unitRulerOld hs stripe)

def texFixedSecondBReplace {p b : Nat} (hb : 0<ConsumedPackedB b) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) (y : Fin (ConsumedPackedB b)) : Fin (TexFixedSecondFullB p b) :=
  let raw := texPreparedChildRawB hB hp hbody hret w
  let hs := unaryShortShelfInnerPositive _ (unaryShortShelfInnerPositive _ hb)
  let hn := consumedInnerPositive _ hs
  let inner := consumedPackedInner hn raw
  let stripe := consumedPackedKeepB hn raw
  let shelf := unitRulerOld hs stripe
  let changed := unaryShortShelfReplace hb shelf y
  let next := unitRulerPack hs changed (unitRulerBits stripe)
  texPreparedChildReplaceRawB hB hp hbody hret w
    (unitRulerPack (consumedInnerPositive _ hn) (unitRulerPack hn next (unitRulerBits inner)) (unitRulerBits raw))

theorem texFixedSecondBReplaceRead {p b : Nat} (hb : 0<ConsumedPackedB b) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) (y : Fin (ConsumedPackedB b)) :
    texFixedSecondBRead hb hp hB hbody hret (texFixedSecondBReplace hb hp hB hbody hret w y)=y := by
  unfold texFixedSecondBRead texFixedSecondBReplace
  dsimp only
  rw [(texPreparedChildReplaceRawBBankFields hB hp hbody hret w _).1]
  unfold consumedPackedKeepB consumedPackedInner
  rw [(unitRulerPackFields _ _ _).1,(unitRulerPackFields _ _ _).1,(unitRulerPackFields _ _ _).1]
  unfold unaryShortShelfReplace unaryShortShelfOld unaryShortShelfInner unaryShortShelfPack
  rw [(unitRulerPackFields _ _ _).1,(unitRulerPackFields _ _ _).1]

/-- Read the original first-pass short shelf, independently of the
deeper two second-count planes. -/
def texFixedSecondFirstShortShelf {p b : Nat} (hb : 0<ConsumedPackedB b) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) : Fin (UnaryShortShelfB (ConsumedPackedB b)) :=
  let hs := unaryShortShelfInnerPositive _ (unaryShortShelfInnerPositive _ hb)
  let hn := consumedInnerPositive _ hs
  unitRulerOld hs (consumedPackedKeepB hn (texPreparedChildRawB hB hp hbody hret w))

theorem texFixedSecondBReplaceKeepsActualShortBits {p b : Nat} (hb : 0<ConsumedPackedB b) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) (v : Fin (ConsumedPackedB b)) :
    let S := texFixedSecondFirstShortShelf hb hp hB hbody hret
    let x := texFixedSecondBReplace hb hp hB hbody hret w v
    unaryShortShelfActive hb (S x)=unaryShortShelfActive hb (S w) ∧
    unaryShortShelfFirst (S x)=unaryShortShelfFirst (S w) ∧
    unaryShortShelfLast (S x)=unaryShortShelfLast (S w) := by
  intro S x
  have shelf : S x=unaryShortShelfReplace hb (S w) v := by
    unfold S x texFixedSecondFirstShortShelf texFixedSecondBReplace
    dsimp only
    rw [(texPreparedChildReplaceRawBBankFields hB hp hbody hret w _).1]
    unfold consumedPackedKeepB consumedPackedInner
    rw [(unitRulerPackFields _ _ _).1,(unitRulerPackFields _ _ _).1,(unitRulerPackFields _ _ _).1]
  rw [shelf]
  unfold unaryShortShelfReplace unaryShortShelfPack
  let w0 := S w
  let inner := unitRulerPack hb v (unitRulerBits (unaryShortShelfInner hb w0))
  have top := unitRulerPackFields (unaryShortShelfInnerPositive _ hb) inner (unitRulerBits w0)
  have btm := unitRulerPackFields hb v (unitRulerBits (unaryShortShelfInner hb w0))
  have aim : unaryShortShelfInner hb
      (unitRulerPack (unaryShortShelfInnerPositive _ hb) inner (unitRulerBits w0))=inner := top.1
  refine ⟨?_,congrArg rulerLowBit top.2,congrArg rulerHighBit top.2⟩
  unfold unaryShortShelfActive
  rw [aim]
  exact congrArg rulerLowBit btm.2


/-- Token/first/last in a UnaryCountCodec are observers on its kept
projection, not on the full word. Pack the actual preserved short
bits with the true inner old word in the decoded view. This packing
is semantic only; it does not write or add a tape track. -/
def texFixedActualSecondCountCodec {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))) :
    UnaryCountCodec (TexFixedSecondFullA r a) (TexFixedSecondFullB p b) a (UnaryShortShelfB b) := by
  let readA := texFixedSecondARead ha hA hr
  let putA := texFixedSecondAReplace ha hA hr
  let readB := texFixedSecondBRead hb hp hB hbody hret
  let putB := texFixedSecondBReplace hb hp hB hbody hret
  let shelf := texFixedSecondFirstShortShelf hb hp hB hbody hret
  let raw := packedUnaryCount a b ha0 hb0 (fun _ => false) (fun _ => false) (fun _ => false)
  let view (w : Fin (TexFixedSecondFullB p b)) :=
    unaryShortShelfPack hb0 (raw.keepB (readB w))
      (rulerTwoBits (unaryShortShelfActive hb (shelf w)) false)
      (rulerTwoBits (unaryShortShelfFirst (shelf w)) (unaryShortShelfLast (shelf w)))
  have ra (w x) : readA (putA w x)=x := texFixedSecondAReplaceRead ha hA hr w x
  have rb (w x) : readB (putB w x)=x := texFixedSecondBReplaceRead hb hp hB hbody hret w x
  have keep (w x) (same : raw.keepB x=raw.keepB (readB w)) : view (putB w x)=view w := by
    obtain ⟨live,first,last⟩ := texFixedSecondBReplaceKeepsActualShortBits hb hp hB hbody hret w x
    unfold view
    rw [rb,same]
    have live' : unaryShortShelfActive hb (shelf (putB w x))=unaryShortShelfActive hb (shelf w) := live
    have first' : unaryShortShelfFirst (shelf (putB w x))=unaryShortShelfFirst (shelf w) := first
    have last' : unaryShortShelfLast (shelf (putB w x))=unaryShortShelfLast (shelf w) := last
    rw [live',first',last']
  exact {
    keepA := fun w => raw.keepA (readA w)
    keepB := view
    token := unaryShortShelfActive hb0
    first := unaryShortShelfFirst
    last := unaryShortShelfLast
    consumed := fun w => raw.consumed (readB w)
    putCount := fun w x => putB w (raw.putCount (readB w) x)
    countRead := by intro w x; rw [rb]; exact raw.countRead _ _
    countKeep := fun w x => keep w _ (raw.countKeep _ x)
    singleA := fun w => putA w (raw.singleA (readA w))
    singleB := fun w => putB w (raw.singleB (readB w))
    seedKeepA := by intro w; rw [ra]; exact raw.seedKeepA _
    seedKeepB := fun w => keep w _ (raw.seedKeepB _)
    seedCount := by intro w; rw [rb]; exact raw.seedCount _ }

/-- The semantic header reads exactly the original corrected short
shelf, whose physical bits remain fixed during the second count. -/
theorem texFixedActualSecondCountReadsShortShelf {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) :
    let U := texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret
    let S := texFixedSecondFirstShortShelf hb hp hB hbody hret w
    U.token (U.keepB w)=unaryShortShelfActive hb S ∧
    U.first (U.keepB w)=unaryShortShelfFirst S ∧
    U.last (U.keepB w)=unaryShortShelfLast S := by
  intro U S
  let v := consumedPackedKeepB hb0 (texFixedSecondBRead hb hp hB hbody hret w)
  let live := unaryShortShelfActive hb S
  let first := unaryShortShelfFirst S
  let last := unaryShortShelfLast S
  let work := rulerTwoBits live false
  let ends := rulerTwoBits first last
  let pack := unaryShortShelfPack hb0 v work ends
  have val : U.keepB w=pack := rfl
  have token : U.token=unaryShortShelfActive hb0 := rfl
  have atFirst : U.first=unaryShortShelfFirst := rfl
  have atLast : U.last=unaryShortShelfLast := rfl
  rw [val,token,atFirst,atLast]
  have outer := unitRulerPackFields (unaryShortShelfInnerPositive _ hb0) (unitRulerPack hb0 v work) ends
  have inner := unitRulerPackFields hb0 v work
  have hi : unaryShortShelfInner hb0 pack=unitRulerPack hb0 v work := outer.1
  refine ⟨?_,(congrArg rulerLowBit outer.2).trans (rulerTwoBitsRead first last).1,
    (congrArg rulerHighBit outer.2).trans (rulerTwoBitsRead first last).2⟩
  unfold unaryShortShelfActive
  rw [hi,inner.2]
  exact (rulerTwoBitsRead live false).1

end TwoTapes.Physical.Preparation
