module

public import WindowUnaryShortShelfCore

public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem unaryShortShelfPackFields {b : Nat} (word : 0<b) (raw : Fin b) (work ends : Fin 4) :
    let out := unaryShortShelfPack word raw work ends
    unaryShortShelfOld word out=raw ∧ unitRulerBits (unaryShortShelfInner word out)=work ∧ unitRulerBits out=ends := by
  let out := unaryShortShelfPack word raw work ends
  have outer := unitRulerPackFields (unaryShortShelfInnerPositive b word) (unitRulerPack word raw work) ends
  have inner : unaryShortShelfInner word out=unitRulerPack word raw work := outer.1
  have inside := unitRulerPackFields word raw work
  refine ⟨?_,?_,outer.2⟩
  · change unitRulerOld word (unaryShortShelfInner word out)=raw
    rw [inner]
    exact inside.1
  · change unitRulerBits (unaryShortShelfInner word out)=work
    rw [inner]
    exact inside.2

theorem unaryShortShelfReplaceFields {b : Nat} (word : 0<b) (w : Fin (UnaryShortShelfB b))
    (raw : Fin b) :
    let out := unaryShortShelfReplace word w raw
    unaryShortShelfOld word out=raw ∧
    unaryShortShelfActive word out=unaryShortShelfActive word w ∧
    unaryShortShelfFirst out=unaryShortShelfFirst w ∧
    unaryShortShelfLast out=unaryShortShelfLast w := by
  intro out
  have law := unaryShortShelfPackFields word raw (unitRulerBits (unaryShortShelfInner word w)) (unitRulerBits w)
  exact ⟨law.1,congrArg rulerLowBit law.2.1,congrArg rulerLowBit law.2.2,congrArg rulerHighBit law.2.2⟩

theorem unaryShortShelfStampFields {b : Nat} (word : 0<b) (w : Fin (UnaryShortShelfB b))
    (active first last : Bool) :
    let out := unaryShortShelfStamp word w active first last
    unaryShortShelfOld word out=unaryShortShelfOld word w ∧
    unaryShortShelfActive word out=active ∧ unaryShortShelfFirst out=first ∧ unaryShortShelfLast out=last ∧
    rulerHighBit (unitRulerBits (unaryShortShelfInner word out))=
      rulerHighBit (unitRulerBits (unaryShortShelfInner word w)) := by
  intro out
  let spare := rulerHighBit (unitRulerBits (unaryShortShelfInner word w))
  have law := unaryShortShelfPackFields word (unaryShortShelfOld word w) (rulerTwoBits active spare)
    (rulerTwoBits first last)
  have work := rulerTwoBitsRead active spare
  have ends := rulerTwoBitsRead first last
  exact ⟨law.1,(congrArg rulerLowBit law.2.1).trans work.1,
    (congrArg rulerLowBit law.2.2).trans ends.1,(congrArg rulerHighBit law.2.2).trans ends.2,
    (congrArg rulerHighBit law.2.1).trans work.2⟩

end TwoTapes.Physical.Preparation
