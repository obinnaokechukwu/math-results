module

public import WindowUnaryShortShelfRows
public import WindowUnaryLiteralShortCopy
public import WindowUnaryShortShelfLift
public import WindowUnaryConsumedScheduleCore
public import WindowUnaryFramePaintCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Delegate the old count and singleton writes on the entire old
word, retaining both physically distinct short digits. In
particular, no read-only header projection needs to encode a
mutable short field. -/
def unaryShortShelfCountCodecForCopy {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb) (word : 0<b) :
    UnaryCountCodec a (UnaryShortShelfB b) pa pb where
  keepA := U.keepA
  keepB w := U.keepB (unaryShortShelfOld word w)
  token := U.token
  first := U.first
  last := U.last
  consumed w := U.consumed (unaryShortShelfOld word w)
  putCount w v := unaryShortShelfReplace word w (U.putCount (unaryShortShelfOld word w) v)
  countRead w _v := (congrArg U.consumed (unaryShortShelfReplaceFields word w _).1).trans (U.countRead _ _)
  countKeep w _v := (congrArg U.keepB (unaryShortShelfReplaceFields word w _).1).trans (U.countKeep _ _)
  singleA := U.singleA
  singleB w := unaryShortShelfReplace word w (U.singleB (unaryShortShelfOld word w))
  seedKeepA := U.seedKeepA
  seedKeepB w := (congrArg U.keepB (unaryShortShelfReplaceFields word w _).1).trans (U.seedKeepB _)
  seedCount w := (congrArg U.consumed (unaryShortShelfReplaceFields word w _).1).trans (U.seedCount _)


/-- Keep the genuine old ruler readers. The widened B observations
are the projections of the old bank's actual B words. -/
def unaryShortShelfRulerViewForCopy {a b pa pb : Nat} {U : UnaryCountCodec a b pa pb}
    (V : UnaryCountRulerView U) (word : 0<b) :
    UnaryCountRulerView (unaryShortShelfCountCodecForCopy U word) where
  lowA := V.lowA
  highA := V.highA
  lowB w := V.lowB (unaryShortShelfOld word w)
  highB w := V.highB (unaryShortShelfOld word w)
  seedA := V.seedA
  seedB w := by
    change V.lowB (unaryShortShelfOld word
        (unaryShortShelfReplace word w (U.singleB (unaryShortShelfOld word w))))=true ∧
      V.highB (unaryShortShelfOld word
        (unaryShortShelfReplace word w (U.singleB (unaryShortShelfOld word w))))=true
    rw [(unaryShortShelfReplaceFields word w _).1]
    exact V.seedB _

/-- The old B guide remains held by genuine count writes, and the
two new short digits are orthogonal (the latter is a separate
constructor theorem). -/
theorem unaryShortShelfCountReadsLongForCopy {a b pa pb : Nat} {U : UnaryCountCodec a b pa pb}
    (V : UnaryCountRulerView U) (word : 0<b)
    (low : ∀ w v, V.lowB (U.putCount w v)=V.lowB w)
    (high : ∀ w v, V.highB (U.putCount w v)=V.highB w) :
    let W := unaryShortShelfRulerViewForCopy V word
    let U' := unaryShortShelfCountCodecForCopy U word
    (∀ w v, W.lowB (U'.putCount w v)=W.lowB w) ∧
    (∀ w v, W.highB (U'.putCount w v)=W.highB w) := by
  intro W U'
  constructor
  · intro w v
    change V.lowB (unaryShortShelfOld word (unaryShortShelfReplace word w (U.putCount (unaryShortShelfOld word w) v)))=
      V.lowB (unaryShortShelfOld word w)
    rw [(unaryShortShelfReplaceFields word w _).1]
    exact low _ _
  · intro w v
    change V.highB (unaryShortShelfOld word (unaryShortShelfReplace word w (U.putCount (unaryShortShelfOld word w) v)))=
      V.highB (unaryShortShelfOld word w)
    rw [(unaryShortShelfReplaceFields word w _).1]
    exact high _ _

/-- The same old A painter action; its B low marker is read through
the shelf without converting or moving either physical tape. -/
def unaryShortShelfFrameCodecForCopy {a b p : Nat} (C : UnaryFramePaintCodec a b p) (word : 0<b) :
    UnaryFramePaintCodec a (UnaryShortShelfB b) p where
  lowB w := C.lowB (unaryShortShelfOld word w)
  lowA := C.lowA
  highA := C.highA
  keepA := C.keepA
  stampA := C.stampA
  wroteLow := C.wroteLow
  wroteHigh := C.wroteHigh
  wroteKeep := C.wroteKeep

theorem unaryShortShelfSameLowForCopy {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (V : UnaryCountRulerView U) (C : UnaryFramePaintCodec a b p) (word : 0<b)
    (same : C.lowB=V.lowB) :
    (unaryShortShelfFrameCodecForCopy C word).lowB=(unaryShortShelfRulerViewForCopy V word).lowB := by
  change (fun w => C.lowB (unaryShortShelfOld word w))=fun w => V.lowB (unaryShortShelfOld word w)
  rw [same]

/-- Input conversion is a literal representation at tick 0, not an
unpaid operation inside a run. Both short digits can start dirty. -/
def unaryShortShelfSeedCfgForCopy {q a b : Nat} (word : 0<b) (work ends : Int → Fin 4)
    (c : Configuration q a b) : Configuration q a (UnaryShortShelfB b) :=
  ⟨c.state,c.tapeA,fun z => unaryShortShelfPack word (c.tapeB z) (work z) (ends z),c.headA,c.headB⟩

theorem unaryShortShelfSeedProjectForCopy {q a b : Nat} (word : 0<b) (work ends : Int → Fin 4)
    (c : Configuration q a b) :
    unaryShortShelfProject word (unaryShortShelfSeedCfgForCopy word work ends c)=c := by
  have erase : (fun z => unaryShortShelfOld word (unaryShortShelfPack word (c.tapeB z) (work z) (ends z)))=c.tapeB := by
    funext z
    exact (unaryShortShelfPackFields word (c.tapeB z) (work z) (ends z)).1
  cases c with
  | mk state tapeA tapeB headA headB =>
    change (⟨state,tapeA,(fun z => unaryShortShelfOld word
      (unaryShortShelfPack word (tapeB z) (work z) (ends z))),headA,headB⟩ : Configuration q a b)=
      ⟨state,tapeA,tapeB,headA,headB⟩
    rw [erase]

/-- Physical two-digit shelf stamp, using the exact tracked constructor
and its audited field projections, independent of historical TrimCore. -/
def unaryShortShelfLiteralFieldsForCopy {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (word : 0<b) :
    LiteralShortCopyFields (p := b) (unaryShortShelfCountCodecForCopy U word) where
  live := unaryShortShelfActive word
  first := unaryShortShelfFirst
  last := unaryShortShelfLast
  keep := unaryShortShelfOld word
  put := unaryShortShelfStamp word
  wroteLive w a f l := (unaryShortShelfStampFields word w a f l).2.1
  wroteFirst w a f l := (unaryShortShelfStampFields word w a f l).2.2.1
  wroteLast w a f l := (unaryShortShelfStampFields word w a f l).2.2.2.1
  holdsHeader w a f l := congrArg U.keepB (unaryShortShelfStampFields word w a f l).1
  holdsCount w a f l := congrArg U.consumed (unaryShortShelfStampFields word w a f l).1
  holdsKeep w a f l := (unaryShortShelfStampFields word w a f l).1

end TwoTapes.Physical.Preparation
