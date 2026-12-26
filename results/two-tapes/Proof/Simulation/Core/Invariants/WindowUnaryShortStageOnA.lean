module

public import WindowUnaryRulerPackedCodec
public import WindowUnaryRulerAlternation
public import WindowUnaryRulerSingleCopyCore
import WindowUnaryRulerSingleCopyMeasured

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- First leg of the same-tape relocation: physically B to A,
writing only A's chosen outer ruler digit. -/
def unaryShortStageOnATable (a b : Nat) (ha : 0<a) (hb : 0<b) :
    Table 2 (UnitRulerB a) (UnitRulerB b) :=
  rulerSwapTable (rulerSingleCopyTable (packedRulerDouble b a hb ha))

theorem unaryShortStageOnA {a b : Nat} (ha : 0<a) (hb : 0<b)
    (c : Configuration 2 (UnitRulerB a) (UnitRulerB b))
    (m : Nat) (positive : 0<m) (entry : c.state=0)
    (chart : ∀ i : Nat, i<m →
      let w := c.tapeB (c.headB+Int.ofNat i)
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m))
    (ownsA ownsB scratchA : Int → Prop)
    (grantA : ∀ i : Nat, i<m → ownsA (c.headA+Int.ofNat i) ∧ scratchA (c.headA+Int.ofNat i))
    (readB : ∀ i : Nat, i<m → ownsB (c.headB+Int.ofNat i)) :
    let R := run (unaryShortStageOnATable a b ha hb) c
    (∀ t : Nat, t≤m →
      let x := R t
      x.state=(if t=m then 1 else 0) ∧
      x.headA=c.headA+Int.ofNat (min t (m-1)) ∧ x.headB=c.headB+Int.ofNat (min t (m-1)) ∧
      ownsA x.headA ∧ ownsB x.headB ∧ scratchA x.headA ∧ x.tapeB=c.tapeB ∧
      (∀ z : Int, unitRulerOld ha (x.tapeA z)=unitRulerOld ha (c.tapeA z)) ∧
      (∀ z : Int, (∀ i : Nat, i<t → z≠c.headA+Int.ofNat i) → x.tapeA z=c.tapeA z)) ∧
    (∀ t : Nat, t<m → (R t).state=0) ∧ (R m).state=1 ∧
    (∀ i : Nat, i<m →
      unitRulerBits ((R m).tapeA (c.headA+Int.ofNat i))=rulerTwoBits (decide (i=0)) (decide (i+1=m))) := by
  intro R
  let D := packedRulerDouble b a hb ha
  let source := rulerSwapCfg c
  let localRun := run (rulerSingleCopyTable D) source
  have certified : rulerSourceCertified D m source :=
    ⟨fun i hi => (chart i hi).1,fun i hi => (chart i hi).2⟩
  have start : source.state=0 := entry
  obtain ⟨frames,earlier,done⟩ :=
    rulerSingleCopyMeasured D m source positive start certified ownsB ownsA scratchA readB grantA
  have swapped (t : Nat) : R t=rulerSwapCfg (localRun t) :=
    rulerSwapRun (rulerSingleCopyTable D) source t
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    rw [swapped t]
    obtain ⟨frame,ownedB,ownedA,writableA,projected⟩ := frames t ht
    exact ⟨frame.mode,frame.atB,frame.atA,ownedA,ownedB,writableA,frame.heldA,projected,frame.exterior⟩
  · intro t ht
    rw [swapped t]
    exact earlier t ht
  · rw [swapped m]
    exact done
  · intro i hi
    rw [swapped m]
    have ink := ((frames m (Nat.le_refl _)).1).written i hi
    change (localRun m).tapeB (c.headA+Int.ofNat i)=
      unitRulerPack ha (unitRulerOld ha (c.tapeA (c.headA+Int.ofNat i)))
        (rulerTwoBits (decide (i=0)) (decide (i+1=m))) at ink
    exact (congrArg unitRulerBits ink).trans (unitRulerPackFields ha _ _).2

end TwoTapes.Physical.Preparation
