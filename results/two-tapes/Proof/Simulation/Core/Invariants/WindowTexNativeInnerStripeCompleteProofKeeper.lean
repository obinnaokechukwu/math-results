module
public import WindowTexPreparedChildBInnerStripeAtQ28
public import WindowTexPreparedInnerStripeCountHold
public import WindowTexOriginalBStripeProofKeeperIndependence

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A proof-only richer kept view for the original native inner B
stripe, carrying its actual complete count/header read and actual
consumed digit. Its actual low tests, high test and stamp are
identical to the native painter. It constructs no new physical
alphabet or runtime mode, and installs exactly the original rows. -/
theorem texNativeInnerStripeCompleteProofKeeper {a b r p : Nat}
    (ha : 0<a) (hb0 : 0<b) (hb : 0<UnitRulerB b)
    (hA : 0<ConsumedPackedA a) (hr : 0<r)
    (hB : 0<ConsumedPackedB (UnitRulerB b)) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b)))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b))))))
    (aLow : Fin (TexPreparedChildA r a)→Bool) :
    let raw : UnaryCountCodec (ConsumedPackedA a) (ConsumedPackedB (UnitRulerB b)) a (UnitRulerB b) :=
      packedUnaryCount a (UnitRulerB b) ha hb (fun _=>false) (fun _=>false) (fun _=>false)
    let U : UnaryCountCodec (TexPreparedChildA r a) (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b))) a (TexChildHeaderAlphabet p) :=
      texPreparedBankCountCodec (a:=a) (b:=ConsumedPackedB (UnitRulerB b)) (r:=r) (p:=p) (pa:=a) (pb:=UnitRulerB b) hA hr hB hp hbody hret raw
    let native := texPreparedChildBInnerStripePainter hb0 hb hB hp hbody hret aLow
    ∃ B : UnaryFramePaintCodec (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b)))
      (TexPreparedChildA r a) (2*TexChildHeaderAlphabet p),
      B.lowB=native.lowB ∧ B.lowA=native.lowA ∧ B.highA=native.highA ∧
      B.stampA=native.stampA ∧
      (∀ x y,B.keepA x=B.keepA y→U.keepB x=U.keepB y ∧ U.consumed x=U.consumed y) ∧
      (∀ old : Table 26 (TexPreparedChildA r a) (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b))),
        unaryBReturnTable (unaryBFieldPaintTable old B) B.lowA=
          unaryBReturnTable (unaryBFieldPaintTable old native) native.lowA) := by
  intro raw U native
  let keep := fun w : Fin (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b))) =>
    stationarySlotWord (if U.consumed w then (1 : Fin 2) else 0) (U.keepB w)
  let B : UnaryFramePaintCodec (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b)))
      (TexPreparedChildA r a) (2*TexChildHeaderAlphabet p) := {
    lowB := native.lowB
    lowA := native.lowA
    highA := native.highA
    keepA := keep
    stampA := native.stampA
    wroteLow := native.wroteLow
    wroteHigh := native.wroteHigh
    wroteKeep := by
      intro w lo hi
      have held := texPreparedInnerStripeHoldsCountHeader ha hb0 hb hA hr hB hp hbody hret w (rulerTwoBits lo hi)
      change keep (texPreparedChildPutInnerStripe hb0 hb hB hp hbody hret w (rulerTwoBits lo hi))=keep w
      unfold keep
      rw [held.1,held.2] }
  refine ⟨B,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro x y eq
    change keep x=keep y at eq
    have hdEq := congrArg (stationarySlotOld (by decide : 0<2)) eq
    have ctEq := congrArg (stationarySlotPayload (by decide : 0<2)) eq
    dsimp only [keep] at hdEq ctEq
    rw [stationarySlotOld_word,stationarySlotOld_word] at hdEq
    rw [stationarySlotPayload_word,stationarySlotPayload_word] at ctEq
    refine ⟨hdEq,?_⟩
    cases hx : U.consumed x <;> cases hy : U.consumed y <;> simp [hx,hy] at ctEq ⊢
  · intro old
    exact texOriginalBStripeProofKeeperIndependence old B native rfl rfl rfl

end TwoTapes.Physical.Preparation
