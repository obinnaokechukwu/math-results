module
public import WindowTexFixedSecondLiftedActualBankLaw
public import WindowUnaryCountLiteralSchedule

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texFixedActualSecondRulerView {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))) :
    UnaryCountRulerView (texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret) := by
  let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let V := texConsumedPackedOuterRulerView ha0 hb0 (fun _ => false) (fun _ => false) (fun _ => false)
  refine {
    lowA := V.lowA ∘ P.readA
    highA := V.highA ∘ P.readA
    lowB := V.lowB ∘ P.readB
    highB := V.highB ∘ P.readB
    seedA := ?_
    seedB := ?_ }
  · intro w
    let raw := packedUnaryCount a b ha0 hb0 (fun _ => false) (fun _ => false) (fun _ => false)
    change V.lowA (P.readA (P.putA w (raw.singleA (P.readA w))))=true ∧
      V.highA (P.readA (P.putA w (raw.singleA (P.readA w))))=true
    rw [P.readPutA]
    exact V.seedA _
  · intro w
    let raw := packedUnaryCount a b ha0 hb0 (fun _ => false) (fun _ => false) (fun _ => false)
    change V.lowB (P.readB (P.putB w (raw.singleB (P.readB w))))=true ∧
      V.highB (P.readB (P.putB w (raw.singleB (P.readB w))))=true
    rw [P.readPutB]
    exact V.seedB _

theorem texFixedActualSecondBanksAndCountHold {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))) :
    let U := texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret
    let W := texFixedActualSecondRulerView ha0 hb0 ha hb hA hr hp hB hbody hret
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let ab := texFixedSecondLiftBank P (rulerDoubleTable (consumedPackedAB a b ha0 hb0))
    let ba := texFixedSecondLiftBank P (rulerSwapTable (rulerDoubleTable (consumedPackedBA a b ha0 hb0)))
    unaryCountLocalBankLaw W ab ba ∧
      (∀ y v,W.lowB (U.putCount y v)=W.lowB y) ∧
      (∀ y v,W.highB (U.putCount y v)=W.highB y) := by
  intro U W P ab ba
  let raw := packedUnaryCount a b ha0 hb0 (fun _ => false) (fun _ => false) (fun _ => false)
  let V := texConsumedPackedOuterRulerView ha0 hb0 (fun _ => false) (fun _ => false) (fun _ => false)
  let shelf := texFixedSecondFirstShortShelf hb hp hB hbody hret
  let see (y : Fin (TexFixedSecondFullB p b)) :=
    (unaryShortShelfActive hb (shelf y),unaryShortShelfFirst (shelf y),unaryShortShelfLast (shelf y))
  have keepsShort (w v) : see (P.putB w v)=see w := by
    obtain ⟨h1,h2,h3⟩ := texFixedSecondBReplaceKeepsActualShortBits hb hp hB hbody hret w v
    change (unaryShortShelfActive hb (shelf (P.putB w v)),unaryShortShelfFirst (shelf (P.putB w v)),
      unaryShortShelfLast (shelf (P.putB w v)))=_
    have e1 : unaryShortShelfActive hb (shelf (P.putB w v))=unaryShortShelfActive hb (shelf w) := h1
    have e2 : unaryShortShelfFirst (shelf (P.putB w v))=unaryShortShelfFirst (shelf w) := h2
    have e3 : unaryShortShelfLast (shelf (P.putB w v))=unaryShortShelfLast (shelf w) := h3
    rw [e1,e2,e3]
  have keepB (w v) (h : raw.keepB (P.readB w)=raw.keepB (P.readB v))
      (e : see w=see v) : U.keepB w=U.keepB v := by
    have active := congrArg Prod.fst e
    have first := congrArg (fun x : Bool×Bool×Bool => x.2.1) e
    have last := congrArg (fun x : Bool×Bool×Bool => x.2.2) e
    change unaryShortShelfPack hb0 (raw.keepB (P.readB w))
      (rulerTwoBits (unaryShortShelfActive hb (shelf w)) false)
      (rulerTwoBits (unaryShortShelfFirst (shelf w)) (unaryShortShelfLast (shelf w)))=_
    change unaryShortShelfActive hb (shelf w)=unaryShortShelfActive hb (shelf v) at active
    change unaryShortShelfFirst (shelf w)=unaryShortShelfFirst (shelf v) at first
    change unaryShortShelfLast (shelf w)=unaryShortShelfLast (shelf v) at last
    rw [h,active,first,last]
    rfl
  refine ⟨?_,?_,?_⟩
  · exact texFixedSecondLiftBankLaw P V W (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩)
      (fun _ => rfl) see keepsShort keepB (fun _ => rfl) _ _
      (texConsumedPackedRawLocalBankLaw ha0 hb0 (fun _ => false) (fun _ => false) (fun _ => false))
  · intro y v
    change V.lowB (P.readB (P.putB y (raw.putCount (P.readB y) v)))=V.lowB (P.readB y)
    rw [P.readPutB]
    exact congrArg rulerLowBit (consumedPackedMarkOuter hb0 _ v)
  · intro y v
    change V.highB (P.readB (P.putB y (raw.putCount (P.readB y) v)))=V.highB (P.readB y)
    rw [P.readPutB]
    exact congrArg rulerHighBit (consumedPackedMarkOuter hb0 _ v)

def texFixedActualSecondRulerMachine {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))) :
    Table 21 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b) :=
  unaryCountTable (texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret)
    (texFixedSecondLiftBank (texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret)
      (rulerDoubleTable (consumedPackedAB a b ha0 hb0)))
    (texFixedSecondLiftBank (texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret)
      (rulerSwapTable (rulerDoubleTable (consumedPackedBA a b ha0 hb0))))

end TwoTapes.Physical.Preparation
