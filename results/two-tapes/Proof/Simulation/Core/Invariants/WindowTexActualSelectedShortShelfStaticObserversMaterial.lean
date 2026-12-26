module
public import WindowTexFixedActualSecondRulerStaticObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Physical first-pass shelf flags on the actual current carrier;
the mutable second ruler below them is not included. -/
def texActualSelectedShortShelfObserverMaterial {p b : Nat}
    (hb : 0<ConsumedPackedB b) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) : Fin (4*4) :=
    let shelf:=texFixedSecondFirstShortShelf hb hp hB hbody hret w
    stationarySlotWord (rulerTwoBits (unaryShortShelfActive hb shelf) false)
      (rulerTwoBits (unaryShortShelfFirst shelf) (unaryShortShelfLast shelf))

/-- Actual low-level second ruler write preserves the encoded
three shelf flags, by its already native literal raw lens law. -/
theorem texActualSelectedShortShelfSecondPutHeldMaterial {p b : Nat}
    (hb : 0<ConsumedPackedB b) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) (v : Fin (ConsumedPackedB b)) :
    texActualSelectedShortShelfObserverMaterial hb hp hB hbody hret
      (texFixedSecondBReplace hb hp hB hbody hret w v)=
      texActualSelectedShortShelfObserverMaterial hb hp hB hbody hret w := by
  obtain ⟨live,first,last⟩:=texFixedSecondBReplaceKeepsActualShortBits hb hp hB hbody hret w v
  unfold texActualSelectedShortShelfObserverMaterial
  dsimp only
  rw [live,first,last]

/-- Every actual current second-count row holds the original first
short-shelf flags, even while writing the lower count/second ruler. -/
theorem texActualSelectedShortShelfStaticObserversMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))) :
    let U:=texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret
    let A:=fun _ : Fin (TexFixedSecondFullA r a)=>(0:Fin 1)
    let B:=texActualSelectedShortShelfObserverMaterial hb hp hB hbody hret
    let M:=texFixedActualSecondRulerMachine ha0 hb0 ha hb hA hr hp hB hbody hret
    (∀ v,B (U.singleB v)=B v) ∧
    (∀ q x y,A (M q x y).writeA=A x ∧ B (M q x y).writeB=B y) := by
  intro U A B M
  let P:=texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  have bput (w v) : B (P.putB w v)=B w :=
    texActualSelectedShortShelfSecondPutHeldMaterial hb hp hB hbody hret w v
  let raw := packedUnaryCount a b ha0 hb0 (fun _ => false) (fun _ => false) (fun _ => false)
  have aseed (w) : A (U.singleA w)=A w := rfl
  have bseed (w) : B (U.singleB w)=B w := bput w (raw.singleB (P.readB w))
  have bmark (w v) : B (U.putCount w v)=B w := bput w (raw.putCount (P.readB w) v)
  have bankHeld (bank : Table 6 (ConsumedPackedA a) (ConsumedPackedB b))
      (q : Fin 6) (x : Fin (TexFixedSecondFullA r a)) (y : Fin (TexFixedSecondFullB p b)) :
      A (texFixedSecondLiftBank P bank q x y).writeA=A x ∧
      B (texFixedSecondLiftBank P bank q x y).writeB=B y := by
    let row := bank q (P.readA x) (P.readB y)
    constructor
    · rfl
    · change B (if row.writeB=P.readB y then y else P.putB y row.writeB)=B y
      split
      · rfl
      · exact bput _ _
  exact ⟨bseed,texActualUnaryCountAdditionalObserverRowsMaterial U _ _ A B
    aseed bseed bmark (bankHeld _) (bankHeld _)⟩

end TwoTapes.Physical.Preparation
