module
public import WindowTexPreparedChildBInnerStripeLens
public import WindowUnaryBFieldFromReverseTraceCut
public import WindowUnaryBReturnFromMeasuredStripe

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Same, literal originally swapped painter, now writing the already
allocated inner B stripe. Its observable held B view is exactly the
complete protected return digit, never used as the navigation stripe. -/
def texPreparedChildBInnerStripePainter {a b p : Nat}
    (hb0 : 0<b) (hb : 0<UnitRulerB b)
    (hB : 0<ConsumedPackedB (UnitRulerB b)) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b)))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b))))))
    (aLow : Fin a → Bool) :
    UnaryFramePaintCodec (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b))) a 4 where
  lowB := aLow
  lowA w := rulerLowBit (texPreparedChildInnerStripeRaw hb (texPreparedChildRawB hB hp hbody hret w))
  highA w := rulerHighBit (texPreparedChildInnerStripeRaw hb (texPreparedChildRawB hB hp hbody hret w))
  keepA := unitRulerBits
  stampA w lo hi := texPreparedChildPutInnerStripe hb0 hb hB hp hbody hret w (rulerTwoBits lo hi)
  wroteLow := by
    intro w lo hi
    have bits := (texPreparedChildPutInnerStripeFields hb0 hb hB hp hbody hret w (rulerTwoBits lo hi)).1
    exact (congrArg rulerLowBit bits).trans (rulerTwoBitsRead lo hi).1
  wroteHigh := by
    intro w lo hi
    have bits := (texPreparedChildPutInnerStripeFields hb0 hb hB hp hbody hret w (rulerTwoBits lo hi)).1
    exact (congrArg rulerHighBit bits).trans (rulerTwoBitsRead lo hi).2
  wroteKeep := by
    intro w lo hi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ret⟩ :=
      texPreparedChildPutInnerStripeFields hb0 hb hB hp hbody hret w (rulerTwoBits lo hi)
    exact ret

/-- True q25→q27→q28 measured B stripe and return on the exact same
prepared physical alphabet. The input cutoff is a first q25 of the
installed old table, never an asserted future q27 or q28. Every new
stripe cell is exactly the original lens write at an explicit caller
lane lease; the finishing return writes no field. -/
theorem texPreparedChildBInnerStripeAtQ28 {a b p : Nat}
    (hb0 : 0<b) (hb : 0<UnitRulerB b)
    (hB : 0<ConsumedPackedB (UnitRulerB b)) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b)))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB b))))))
    (old : Table 26 a (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b))))
    (seed : Configuration 26 a (TexPreparedChildB p (ConsumedPackedB (UnitRulerB b))))
    (aLow : Fin a → Bool) (cut m : Nat) (A B : Int) (positive : 0<m)
    (prior : ∀ t<cut, (run old seed t).state≠25)
    (hit : (run old seed cut).state=25)
    (atA : (run old seed cut).headA=unaryCountAddress A (m-1))
    (atB : (run old seed cut).headB=B)
    (source : ∀ i<m, aLow ((run old seed cut).tapeA ((run old seed cut).headA-Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB stripeLease : Int → Prop)
    (readA : ∀ i<m, ownsA (unaryCountAddress A i))
    (readB : ∀ i<m, ownsB (unaryCountAddress B i))
    (writeStripe : ∀ i<m, stripeLease (unaryCountAddress B i)) :
    let D := texPreparedChildBInnerStripePainter hb0 hb hB hp hbody hret aLow
    let q25 := run old seed cut
    let P := unaryBFieldPaintTable old D
    let S := unaryBReturnTable P D.lowA
    let r := run S (unaryBReturnOldCfg (unaryBFieldOldCfg seed))
    let finish := r (cut+m+m)
    (∀ t≤cut, r t=unaryBReturnOldCfg (unaryBFieldOldCfg (run old seed t))) ∧
    finish.state=28 ∧ finish.headA=A ∧ finish.headB=B ∧ finish.tapeA=q25.tapeA ∧
    (∀ z, unitRulerBits (finish.tapeB z)=unitRulerBits (q25.tapeB z)) ∧
    (∀ i<m, let z := unaryCountAddress B i
      stripeLease z ∧ finish.tapeB z=texPreparedChildPutInnerStripe hb0 hb hB hp hbody hret (q25.tapeB z)
        (rulerTwoBits (decide (i=0)) (decide (i+1=m)))) ∧
    (∀ z, (∀ i<m, z≠unaryCountAddress B i) → finish.tapeB z=q25.tapeB z) := by
  intro D q25 P S r finish
  let seed28 := unaryBFieldOldCfg seed
  let mark := run P seed28 (cut+m)
  obtain ⟨older,earlyStripe,frame,arrived,aAt,bAt,stamp,outside⟩ :=
    unaryBFieldFromReverseTraceCut old D seed cut m A B positive prior hit atA atB source
      ownsA ownsB stripeLease readA readB writeStripe
  have before (t : Nat) (ht : t<cut+m) : (run P seed28 t).state≠27 := by
    by_cases oldTime : t≤cut
    · have tracked : run P seed28 t=unaryBFieldOldCfg (run old seed t) := older t oldTime
      rw [tracked]
      intro impossible
      have value := congrArg (fun mode : Fin 28 => mode.val) impossible
      change (run old seed t).state.val=27 at value
      have range := (run old seed t).state.isLt
      omega
    · let i := t-cut
      have whereAt : t=cut+i := by dsimp [i]; omega
      have inRange : i<m := by dsimp [i]; omega
      rw [whereAt]
      exact earlyStripe i inRange
  have authoredLow (i : Nat) (bound : i<m) :
      D.lowA (mark.tapeB (unaryCountAddress B i))=decide (i=0) := by
    have wrote : mark.tapeB (unaryCountAddress B i)=
        D.stampA (q25.tapeB (unaryCountAddress B i)) (decide (i=0)) (decide (i+1=m)) := stamp i bound
    rw [wrote,D.wroteLow]
  obtain ⟨beforeReturn,_,returnEnd⟩ :=
    unaryBReturnFromMeasuredStripe P D.lowA seed28 (cut+m) m A B positive before
      arrived aAt bAt authoredLow ownsA ownsB (readA 0 positive) readB
  have endPose : finish=(⟨28,mark.tapeA,mark.tapeB,A,B⟩ : Configuration 29 _ _) := returnEnd
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have first : r t=unaryBReturnOldCfg (run P seed28 t) := beforeReturn t (ht.trans (Nat.le_add_right _ _))
    exact first.trans (congrArg unaryBReturnOldCfg (older t ht))
  · exact congrArg (fun x : Configuration 29 _ _ => x.state) endPose
  · exact congrArg (fun x : Configuration 29 _ _ => x.headA) endPose
  · exact congrArg (fun x : Configuration 29 _ _ => x.headB) endPose
  · rw [endPose]
    exact (frame m (Nat.le_refl _)).2.2.1
  · intro z
    rw [endPose]
    exact (frame m (Nat.le_refl _)).2.2.2 z
  · intro i hi
    refine ⟨writeStripe i hi,?_⟩
    rw [endPose]
    exact stamp i hi
  · intro z unowned
    rw [endPose]
    exact outside z unowned

end TwoTapes.Physical.Preparation
