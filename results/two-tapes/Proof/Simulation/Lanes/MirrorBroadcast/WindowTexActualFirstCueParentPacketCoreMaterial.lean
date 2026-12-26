module
public import WindowTexActualRecursiveI4ExplicitDataMaterial
public import WindowTexActualWrappedFrameReturnMaterial
public import WindowTexShortScaleArithmetic

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Compact exact attained cue-only parent packet: one original strict child, genuine reset/cue, same prior Work/visits and all original startup/reset/cue field observations. No later physical order/reflect/mirror execution is assumed. -/
structure TexActualFirstCueParentPacketCoreMaterial {q A B k g u v : Nat}{Nav : Type}
    (_S : Table q A B)
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord A B) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price row s K blocks : Nat) (A1 Bp : Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (read : Fin B→Fin k→Fin g) (marked : Fin B→Fin k→Bool)
    (recordLeft : Fin B→Bool) (returned : Fin q) (cueMode : Fin q)
    (ownsA ownsB _writesA _writesB : Int→Prop)
    (flagA : Fin A→Fin 2) (originA navHighA shortLoA shortHiA : Fin A→Bool)
    (navA : Fin A→Nav)
    (mirrorRead guideLeft : Fin B→Bool) (guideRead : Fin B→Fin (k+1)→Bool)
    (CueInput : Configuration q A B→Configuration q A B→Prop)
    where
  reached : Configuration q A B
  producer : Configuration q A B
  child : Configuration q A B
  finish : Configuration q A B
  reset : Configuration q A B
  cue : Configuration q A B
  startupPaid : Nat
  ingressPaid : Nat
  childPaid : Nat
  resetPaid : Nat
  cuePaid : Nat
  paid : Nat
  paidShape : paid=((startupPaid+ingressPaid)+((childPaid+2)+resetPaid))+cuePaid
  childPositive : 0<childPaid
  returnState : finish.state=returned
  returnA : finish.headA=A1
  returnB : finish.headB=Bp+Int.ofNat s+Int.ofNat (4*2^s+1+(blocks+2)*2^texShortExponent s)
  virt : Fin v
  ord : Nat
  co : Nat
  cur : Nat
  lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))
  logicalOut : TexActualVirtualRecordMaterial k g
  tree : ClockTree
  childRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
  childReports : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
  allReports : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
  evidence : TexActualRelativeChildEvidenceMaterial P source coins read marked epochStart price (texShortExponent s) row (arity s) 0 childPaid finish childRows
  treeBegin : texActualTreeBegin tree=0
  treeStop : texActualTreeStop tree=childPaid
  treeCert : ClockTree.TexActualExponentCertificate source epochStart price (texShortExponent s) (row*arity s) tree
  virtualExit : TexActualVirtualExitMaterial source (2^texShortExponent s) cursor
    ((Bp+Int.ofNat s+Int.ofNat (4*2^s+1+(blocks+2)*2^texShortExponent s))+Int.ofNat (texShortExponent s))
    read marked child reset logical logicalOut childReports
  curEq : cur=cursor+2^texShortExponent s
  ordEq : ord=ordinal+2^texShortExponent s
  resetA : reset.headA=A1
  resetB : reset.headB=Bp+Int.ofNat s+Int.ofNat (4*2^s+1+(blocks+2)*2^texShortExponent s)
  resetLeft : ∀ i≤4*2^texShortExponent s,recordLeft (reset.tapeB (reset.headB+Int.ofNat (texShortExponent s)+Int.ofNat i))=decide (i=0)
  resetCap : resetPaid≤(2*K+5)*2^texShortExponent s
  inputCue : CueInput reset reached
  cleanMirror : ∀ z,Bp≤z → z≤reset.headB-2 → mirrorRead (reset.tapeB z)=false
  startupFlag : ∀ i<K*2^s,flagA (reached.tapeA (producer.headA-Int.ofNat i))=
    if i=K*2^texShortExponent s-1 then (1:Fin 2) else 0
  producerPose : producer.headA=A1+Int.ofNat (K*2^s-1)
  startupHigh : ∀ j<2^texShortScale s,∀ i<K*2^texShortExponent s,
    navHighA (reached.tapeA (A1+Int.ofNat (j*(K*2^texShortExponent s)+i)))=decide (i+1=K*2^texShortExponent s)
  startupOrigin : ∀ i<K*2^s,originA (reached.tapeA (A1+Int.ofNat i))=decide (i=0)
  resetChart : ∀ i<K*2^texShortExponent s,let w:=reset.tapeA (A1+Int.ofNat i)
    navHighA w=decide (i+1=K*2^texShortExponent s) ∧ originA w=decide (i=0)
  resetExteriorA : ∀ z,z<A1 ∨ A1+Int.ofNat (K*2^texShortExponent s)≤z → reset.tapeA z=reached.tapeA z
  cueFlag : ∀ z,flagA (cue.tapeA z)=flagA (reset.tapeA z)
  cueNav : ∀ z,navA (cue.tapeA z)=navA (reset.tapeA z)
  cueShort : ∀ i<2^texShortExponent s,let w:=cue.tapeA (A1+Int.ofNat i)
    shortLoA w=decide (i=0) ∧ shortHiA w=decide (i+1=2^texShortExponent s)
  cueGuide : ∀ z,Bp+Int.ofNat s+Int.ofNat (4*2^s+1)≤z → z<reset.headB-2 →
    guideLeft (cue.tapeB z)=decide (z=Bp+Int.ofNat s+Int.ofNat (4*2^s+1)) ∧
    (∀ l,guideRead (cue.tapeB z) l=decide (l=Fin.last k ∧
      z=Bp+Int.ofNat s+Int.ofNat (4*2^s+1)+Int.ofNat (6*2^texShortExponent s))) ∧
    mirrorRead (cue.tapeB z)=false
  cueState : cue.state=cueMode
  cueHeadA : cue.headA=A1
  cueHeadB : cue.headB=Bp+Int.ofNat s
  work : texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=
    some (texActualNonrootPhysicalWrap (u:=u) cue virt ord co cur lat,allReports)
  fence : ∀ t≤paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
    ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)

end TwoTapes.Physical.Preparation
