module
public import WindowTexActualOuterQuietPhysicalPhaseFenceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual already measured positive outer closing phase,
with its native local copy clock, exact selector/forward/close
clock, complete next root physical chart and exact actual
same-P Work. It is compact so the outer final join need not
re-elaborate the selected local dependent existential. -/
structure TexActualOuterPositiveClosingPhasePacketMaterial {q u v a b k g : Nat}
    (S : Table q a b)
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (arena s : Nat) (origin : Fin 2→Int) (D0 : Int)
    (returned : Configuration q a b) (virt : Fin v) (ord co cur : Nat)
    (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (output : TexActualVirtualRecordMaterial k g) (growEntry : Fin q)
    (readA : Fin a→Fin k→Fin g×Bool) (masterLow masterHigh token first last : Fin b→Bool) where
  closePaid : Nat
  paid : Nat
  closeBound : closePaid≤14*2^s+2+k*(18*2^s+3)+(3*2^s+2)
  paidShape : paid=3+(s+1+(closePaid+1))
  finish : Configuration q a b
  finishEq : finish=run S returned paid
  mode : finish.state=growEntry
  headA : finish.headA=0
  headB : finish.headB=D0
  permanent : ∀ z j,readA (finish.tapeA z) j=(output.data j z,decide (z=output.head j))
  master : ∀ i<2^s,let w:=finish.tapeB (D0+Int.ofNat i);masterLow w=decide (i=0)∧masterHigh w=decide (i+1=2^s)
  header : ∀ i,0<i → i≤s → let w:=finish.tapeB (D0-Int.ofNat i);token w=true∧first w=decide (i=s)∧last w=decide (i=1)
  actualWork : ∀ t≤paid,
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (texActualNonrootPhysicalWrap (u:=u) returned virt ord co cur lat)=
      some (texActualNonrootPhysicalWrap (u:=u) (run S returned t) virt ord co cur lat,texTwoTapeOriginalQuietReports (run S returned) cur ord 0 t)
  visits : ∀ t≤paid,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t
    (texActualNonrootPhysicalWrap (u:=u) returned virt ord co cur lat)=some (here,rs) →
    TexActualOuterEpochHeadFenceMaterial origin arena s here.work.header.heads

end TwoTapes.Physical.Preparation
