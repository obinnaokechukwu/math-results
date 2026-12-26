module
public import WindowTexPreparedChildBInnerStripeLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texPreparedInnerStripeHoldsCountHeader
    {a b r p : Nat} (ha : 0<a) (hb0 : 0<b) (hb : 0<UnitRulerB b)
    (hA : 0<ConsumedPackedA a) (hr : 0<r)
    (hB : 0<ConsumedPackedB (UnitRulerB b)) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b)))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b))))))
    (w : Fin (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b)))) (tag : Fin 4) :
    let raw := packedUnaryCount a (UnitRulerB b) ha hb (fun _ => false) (fun _ => false) (fun _ => false)
    let U := texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let v := texPreparedChildPutInnerStripe hb0 hb hB hp hbody hret w tag
    U.keepB v=U.keepB w ∧ U.consumed v=U.consumed w := by
  intro raw U v
  obtain ⟨_,_,_,consumed,_,data,_,_,flags,token,_⟩ :=
    texPreparedChildPutInnerStripeFields hb0 hb hB hp hbody hret w tag
  refine ⟨?_,consumed⟩
  change texHeaderCountView _ hbody (unitRulerOld hret v)=
    texHeaderCountView _ hbody (unitRulerOld hret w)
  unfold texHeaderCountView
  change unitRulerPack _ (unitRulerPack _
      (stationaryTaggedSlotData hp (texHeaderBody hbody (unitRulerOld hret v)))
      (texHeaderFlags hbody (unitRulerOld hret v))) (unitRulerBits (unitRulerOld hret v)) =
    unitRulerPack _ (unitRulerPack _
      (stationaryTaggedSlotData hp (texHeaderBody hbody (unitRulerOld hret w)))
      (texHeaderFlags hbody (unitRulerOld hret w))) (unitRulerBits (unitRulerOld hret w))
  rw [data,flags,token]

theorem texPreparedCountHeaderProgressHeldByWord
    {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (oldWord newWord : Int → Fin b) (B : Int) (s j : Nat)
    (held : ∀ i<s, let z := unaryCountAddress B i
      U.keepB (newWord z)=U.keepB (oldWord z) ∧ U.consumed (newWord z)=U.consumed (oldWord z))
    (head : unaryCountHeader U oldWord B s)
    (progress : unaryCountProgress U oldWord B s j) :
    unaryCountHeader U newWord B s ∧ unaryCountProgress U newWord B s j := by
  constructor
  · intro i hi
    have prior := head i hi
    have eq := (held i hi).1
    change U.token (U.keepB (newWord (unaryCountAddress B i)))=true ∧
      U.first (U.keepB (newWord (unaryCountAddress B i)))=decide (i=0) ∧
      U.last (U.keepB (newWord (unaryCountAddress B i)))=decide (i+1=s)
    rw [eq]
    exact prior
  · intro i hi
    exact (held i hi).2.trans (progress i hi)

end TwoTapes.Physical.Preparation
