module

public import WindowTexChildHeaderPackedClassifier

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Change only the old word underneath the shared header tracks. This
is used by the real child's count/singleton writer, not by token authoring. -/
def texHeaderReplaceBody {b : Nat} (hb : 0<b) (w : Fin (TexChildHeaderAlphabet b)) (v : Fin b) :
    Fin (TexChildHeaderAlphabet b) :=
  unitRulerPack (texHeaderBasePositive b hb)
    (unitRulerPack hb v (texHeaderFlags hb w)) (unitRulerBits w)

theorem texHeaderReplaceBodyFields {b : Nat} (hb : 0<b)
    (w : Fin (TexChildHeaderAlphabet b)) (v : Fin b) :
    texHeaderBody hb (texHeaderReplaceBody hb w v)=v ∧
    texHeaderFlags hb (texHeaderReplaceBody hb w v)=texHeaderFlags hb w ∧
    unitRulerBits (texHeaderReplaceBody hb w v)=unitRulerBits w := by
  have outer := unitRulerPackFields (texHeaderBasePositive b hb)
    (unitRulerPack hb v (texHeaderFlags hb w)) (unitRulerBits w)
  have inner := unitRulerPackFields hb v (texHeaderFlags hb w)
  have lower : unitRulerOld (texHeaderBasePositive b hb) (texHeaderReplaceBody hb w v)=
      unitRulerPack hb v (texHeaderFlags hb w) := outer.1
  refine ⟨?_,?_,outer.2⟩
  · change unitRulerOld hb (unitRulerOld (texHeaderBasePositive b hb) (texHeaderReplaceBody hb w v))=v
    rw [lower,inner.1]
  · change unitRulerBits (unitRulerOld (texHeaderBasePositive b hb) (texHeaderReplaceBody hb w v))=_
    rw [lower,inner.2]

theorem texHeaderCountViewPositive {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb) (hb : 0<b) : 0<pb :=
  Nat.zero_lt_of_lt (U.keepB ⟨0,hb⟩).isLt

def texHeaderCountView {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb) (hb : 0<b)
    (w : Fin (TexChildHeaderAlphabet b)) : Fin (TexChildHeaderAlphabet pb) :=
  let hp := texHeaderCountViewPositive U hb
  unitRulerPack (texHeaderBasePositive pb hp)
    (unitRulerPack hp (U.keepB (texHeaderBody hb w)) (texHeaderFlags hb w)) (unitRulerBits w)

theorem texHeaderCountViewFields {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb) (hb : 0<b)
    (w : Fin (TexChildHeaderAlphabet b)) :
    let hp := texHeaderCountViewPositive U hb
    texHeaderBody hp (texHeaderCountView U hb w)=U.keepB (texHeaderBody hb w) ∧
    texHeaderFlags hp (texHeaderCountView U hb w)=texHeaderFlags hb w ∧
    unitRulerBits (texHeaderCountView U hb w)=unitRulerBits w := by
  intro hp
  have outer := unitRulerPackFields (texHeaderBasePositive pb hp)
    (unitRulerPack hp (U.keepB (texHeaderBody hb w)) (texHeaderFlags hb w)) (unitRulerBits w)
  have inner := unitRulerPackFields hp (U.keepB (texHeaderBody hb w)) (texHeaderFlags hb w)
  have lower : unitRulerOld (texHeaderBasePositive pb hp) (texHeaderCountView U hb w)=
      unitRulerPack hp (U.keepB (texHeaderBody hb w)) (texHeaderFlags hb w) := outer.1
  refine ⟨?_,?_,outer.2⟩
  · change unitRulerOld hp (unitRulerOld (texHeaderBasePositive pb hp) (texHeaderCountView U hb w))=_
    rw [lower,inner.1]
  · change unitRulerBits (unitRulerOld (texHeaderBasePositive pb hp) (texHeaderCountView U hb w))=_
    rw [lower,inner.2]

/-- A real UnaryCountCodec that sees the authored header instead of
stale original metadata, while old consumed/ruler-bank operations
act on their original body fields. This is a fixed-alphabet ABI
choice; it is not a claim that the old unmodified U already sees it. -/
def texHeaderUnaryCountCodec {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb) (hb : 0<b) :
    UnaryCountCodec a (TexChildHeaderAlphabet b) pa (TexChildHeaderAlphabet pb) where
  keepA := U.keepA
  keepB := texHeaderCountView U hb
  token := fun w => decide (unitRulerBits w=(1 : Fin 4))
  first := fun w => rulerLowBit (texHeaderFlags (texHeaderCountViewPositive U hb) w)
  last := fun w => rulerHighBit (texHeaderFlags (texHeaderCountViewPositive U hb) w)
  consumed := fun w => U.consumed (texHeaderBody hb w)
  putCount := fun w v => texHeaderReplaceBody hb w (U.putCount (texHeaderBody hb w) v)
  countRead := by
    intro w v
    rw [(texHeaderReplaceBodyFields hb w _).1]
    exact U.countRead _ _
  countKeep := by
    intro w v
    obtain ⟨body,flags,present⟩ := texHeaderReplaceBodyFields hb w (U.putCount (texHeaderBody hb w) v)
    unfold texHeaderCountView
    rw [body,flags,present,U.countKeep]
  singleA := U.singleA
  singleB := fun w => texHeaderReplaceBody hb w (U.singleB (texHeaderBody hb w))
  seedKeepA := U.seedKeepA
  seedKeepB := by
    intro w
    obtain ⟨body,flags,present⟩ := texHeaderReplaceBodyFields hb w (U.singleB (texHeaderBody hb w))
    unfold texHeaderCountView
    rw [body,flags,present,U.seedKeepB]
  seedCount := by
    intro w
    rw [(texHeaderReplaceBodyFields hb w _).1]
    exact U.seedCount _

/-- Once every one of the actual e tokens is authored, it is a genuine
input chart for the chosen child decoder. One token alone suffices only
when e=1, and no original q0 controller is instantiated here. -/
theorem texHeaderAuthoredChartIsDecoderValid {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (hb : 0<b) (w : Int → Fin (TexChildHeaderAlphabet b))
    (Bc : Int) (e : Nat)
    (chart : ∀ i<e, let x := w (unaryCountAddress Bc i)
      (texChildHeaderPackedWriter hb).token x=true ∧
      (texChildHeaderPackedWriter hb).first x=decide (i=0) ∧
      (texChildHeaderPackedWriter hb).last x=decide (i+1=e)) :
    unaryCountHeader (texHeaderUnaryCountCodec U hb) w Bc e := by
  intro i hi
  let x := w (unaryCountAddress Bc i)
  let hp := texHeaderCountViewPositive U hb
  have fields := texHeaderCountViewFields U hb x
  change decide (unitRulerBits (texHeaderCountView U hb x)=(1 : Fin 4))=true ∧
    rulerLowBit (texHeaderFlags hp (texHeaderCountView U hb x))=decide (i=0) ∧
    rulerHighBit (texHeaderFlags hp (texHeaderCountView U hb x))=decide (i+1=e)
  rw [fields.2.1,fields.2.2]
  exact chart i hi

end TwoTapes.Physical.Preparation
