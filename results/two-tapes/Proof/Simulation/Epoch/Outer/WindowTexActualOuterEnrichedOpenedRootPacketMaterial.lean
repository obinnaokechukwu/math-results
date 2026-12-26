module
public import WindowTexActualOuterMeasuredClosedBoundaryPacketMaterial
public import WindowTexActualOuterPositiveRootReachedEnrichedChartsMaterial
public import WindowTexActualOuterQuietPhysicalPhaseFenceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Compact actually attained positive root opening, on one
literal physical S and split P. It retains exact local paid
components, actual run equality, actual quiet prefix Work,
all visited physical heads, original I1 and independently
authored physical RecordEnd/RecordLeft. The raw closing chart
is that of the same reached configuration, not a future run. -/
structure TexActualOuterEnrichedOpenedRootPacketMaterial {q u v a b k g pa pb : Nat}
    (S : Table q a b)
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (arena s K SB : Nat) (origin : Fin 2→Int) (D0 : Int)
    (old : Configuration q a b) (virt : Fin v) (ord co cur : Nat)
    (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical : TexActualVirtualRecordMaterial k g)
    (zero entry : Fin q) (high : Fin a→Bool) (token first last : Fin b→Bool)
    (U : UnaryCountCodec a b pa pb) (V : TexStationaryRecordView pb k g)
    (readA : Fin a→Fin k→Fin g×Bool) (guideA : Fin a→Fin k→Bool)
    (masterLow masterHigh bToken bFirst bLast recordLeft : Fin b→Bool)
    (readEnd : Fin b→Fin 2) (code : Fin b→Fin 4) where
  growPaid : Nat
  loadPaid : Nat
  homePaid : Nat
  paid : Nat
  growClock : growPaid=7*2^s+2
  loadBound : loadPaid≤43*2^(s+1)+5+(k*(20*2^(s+1)+4)+(16*2^(s+1)+3))
  homeBound : homePaid≤3*2^(s+1)+2
  paidShape : paid=growPaid+1+((2*s+2)+(loadPaid+(4*2^(s+1)+1)+homePaid)+1)+(1+(s+1)+1+(2+1))+1
  finish : Configuration q a b
  finishEq : finish=run S old paid
  headA : finish.headA=0
  headB : finish.headB=D0-Int.ofNat (s+1)
  authored : Configuration 3 a b
  authoredEq : finish=⟨entry,authored.tapeA,authored.tapeB,authored.headA,authored.headB⟩
  frame : TexActualRecursiveFrameInputMaterial zero entry high token first last U V source (epochTotal (s+1)) 0 (s+1) K SB
    0 (D0-Int.ofNat (s+1)) finish logical ord cur
    (TexActualOuterEpochArenaWithinMaterial (origin 0) arena (2^(s+1)))
    (TexActualOuterEpochArenaWithinMaterial (origin 1) arena (2^(s+1)))
    (TexActualOuterEpochArenaWithinMaterial (origin 0) arena (2^(s+1)))
    (TexActualOuterEpochArenaWithinMaterial (origin 1) arena (2^(s+1)))
  endChart : ∀ i≤4*2^(s+1),readEnd (finish.tapeB (D0-Int.ofNat (s+1)+Int.ofNat (s+1)+Int.ofNat i))=(if i=4*2^(s+1) then 1 else 0)
  leftChart : ∀ i≤4*2^(s+1),recordLeft (finish.tapeB (D0-Int.ofNat (s+1)+Int.ofNat (s+1)+Int.ofNat i))=decide (i=0)
  permanent : ∀ z j,readA (finish.tapeA z) j=(logical.data j z,decide (z=logical.head j))
  guide : ∀ z,(-3:Int)*Int.ofNat (2^(s+1))≤z → z≤3*Int.ofNat (2^(s+1)) → ∀ j,
    guideA (finish.tapeA z) j=decide (z=logical.head j-2*Int.ofNat (2^(s+1)))
  master : ∀ i<2^(s+1),let w:=finish.tapeB (D0-Int.ofNat (s+1)+Int.ofNat (s+1)+Int.ofNat i);
    masterLow w=decide (i=0)∧masterHigh w=decide (i+1=2^(s+1))
  header : ∀ i<s+1,let w:=finish.tapeB (D0-Int.ofNat (s+1)+Int.ofNat i);bToken w=true∧bFirst w=decide (i=0)∧bLast w=decide (i+1=s+1)
  callerCode : code (finish.tapeB (finish.headB-1))=0
  callerToken : bToken (finish.tapeB (finish.headB-1))=false
  rootToken : bToken (finish.tapeB (D0-Int.ofNat (s+1)))=true
  actualWork : ∀ t≤paid,
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (texActualNonrootPhysicalWrap (u:=u) old virt ord co cur lat)=
      some (texActualNonrootPhysicalWrap (u:=u) (run S old t) virt ord co cur lat,texTwoTapeOriginalQuietReports (run S old) cur ord 0 t)
  visits : ∀ t≤paid,∀ here rs,
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (texActualNonrootPhysicalWrap (u:=u) old virt ord co cur lat)=some (here,rs) →
      TexActualOuterEpochHeadFenceMaterial origin arena (s+1) here.work.header.heads

end TwoTapes.Physical.Preparation
