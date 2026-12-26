module
public import WindowTexActualRootPositiveReceiptClosingChartsExteriorMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Compact one actually returned positive recursive root.
Its actual Work, relative clock tree, virtual exit, all physical
closing charts and literal raw rectangle exterior are fields
of the same acquired receipt witness. No successful future
execution or separate return configuration is assumed. -/
structure TexActualRootPositiveReturnedChartPacketMaterial {q u v a b k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (returned : Fin q) (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (epochStart price s K SB : Nat) (Bp : Int)
    (child : Configuration q a b) (logical : TexActualVirtualRecordMaterial k g)
    (ctrl : Fin v) (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB : Int→Prop)
    (readA : Fin a→Fin k→Fin g×Bool) (guideA : Fin a→Fin k→Bool)
    (masterLow masterHigh bToken bFirst bLast recordLeft : Fin b→Bool)
    (readEnd : Fin b→Fin 2) (column : Fin b→Fin k→Fin g×Bool) where
  paid : Nat
  finish : Configuration q a b
  virt : Fin v
  ord : Nat
  co : Nat
  cur : Nat
  lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))
  rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
  output : TexActualVirtualRecordMaterial k g
  tree : ClockTree
  positive : 0<paid
  mode : finish.state=returned
  headA : finish.headA=0
  headB : finish.headB=Bp
  actualWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid
    (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=
    some (texActualNonrootPhysicalWrap (u:=u) finish virt ord co cur lat,rows)
  actualExit : TexActualVirtualExitMaterial source (2^s) cursor (Bp+Int.ofNat s) read marked child finish logical output rows
  curAt : cur=cursor+2^s
  ordAt : ord=ordinal+2^s
  visits : ∀ t≤paid,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t
    (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=some (here,rs) →
    ownsA (here.work.header.heads 0)∧ownsB (here.work.header.heads 1)
  permanent : ∀ z j,readA (finish.tapeA z) j=(logical.data j z,decide (z=logical.head j))
  guide : ∀ z,(-3:Int)*Int.ofNat (2^s)≤z → z≤3*Int.ofNat (2^s) → ∀ j,
    guideA (finish.tapeA z) j=decide (z=logical.head j-2*Int.ofNat (2^s))
  master : ∀ i<2^s,let w:=finish.tapeB (Bp+Int.ofNat s+Int.ofNat i);masterLow w=decide (i=0)∧masterHigh w=decide (i+1=2^s)
  endChart : ∀ i≤4*2^s,readEnd (finish.tapeB (Bp+Int.ofNat s+Int.ofNat i))=(if i=4*2^s then 1 else 0)
  leftChart : ∀ i≤4*2^s,recordLeft (finish.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0)
  columns : ∀ i≤4*2^s,∀ j,let z:=logical.head j-2*Int.ofNat (2^s)+Int.ofNat i;
    column (finish.tapeB (Bp+Int.ofNat s+Int.ofNat i)) j=(output.data j z,decide (z=output.head j))
  header : ∀ i<s,let w:=finish.tapeB (Bp+Int.ofNat i);bToken w=true∧bFirst w=decide (i=0)∧bLast w=decide (i+1=s)
  beginAt : texActualTreeBegin tree=0
  stopAt : texActualTreeStop tree=paid
  cert : ClockTree.TexActualExponentCertificate source epochStart price s 0 tree
  exteriorA : ∀ z,z<0 ∨ Int.ofNat (K*2^s)≤z → finish.tapeA z=child.tapeA z
  exteriorB : ∀ z,z<Bp ∨ Bp+Int.ofNat (SB*2^s)≤z → finish.tapeB z=child.tapeB z

end TwoTapes.Physical.Preparation
