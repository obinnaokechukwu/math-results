module
public import WindowTexActualSelectedFixedR6StrictChildCallerExteriorHeaderTreeFromReceiptMaterial
public import WindowTexActualStrictCallerRecoverSameChildSlicesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact physical slices of one actual selected strict child, its
two literal caller ticks, and the actual measured first reset.
All configurations, rows and clock come from that same chosen
smaller receipt and actual selected fixed program. -/
def TexActualFirstStrictReturnSlicesMaterial {q u v a b k g:Nat}{OA:Type}
    (S:Table q a b)
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (read:Fin b → Fin k → Fin g) (marked:Fin b → Fin k → Bool)
    (permanentA:Option (TexTwoTapeOriginalWord a b) → OA)
    (Aj Bc:Int) (exponent K SB paid resetPaid:Nat)
    (child finish:Configuration q a b)
    (ctrl virt:Fin v) (ordinal coin cursor ord co cur:Nat)
    (latch lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical out:TexActualVirtualRecordMaterial k g)
    (rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)))
    (ownsA ownsB:Int → Prop):Prop:=
  let R:=run S finish
  let resumed:=R 2
  let Reset:=run S resumed
  let start:=texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch
  let W:=fun c:Configuration q a b=>texActualNonrootPhysicalWrap (u:=u) c virt ord co cur lat
  let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
  let callerRows:=texTwoTapeOriginalQuietReports R cur ord 0 2
  let resetRows:=texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid
  Work paid start=some (W finish,rows) ∧
  Work 2 (W finish)=some (W resumed,callerRows) ∧
  Work resetPaid (W resumed)=some (W (Reset resetPaid),resetRows) ∧
  TexActualVirtualExitMaterial source (2^exponent) cursor (Bc+Int.ofNat exponent) read marked child finish logical out rows ∧
  TexActualVirtualExitMaterial source (2^exponent) cursor (Bc+Int.ofNat exponent) read marked child resumed logical out (rows++callerRows) ∧
  R 1=⟨(R 1).state,finish.tapeA,finish.tapeB,Aj,Bc-1⟩ ∧
  R 2=⟨(R 2).state,finish.tapeA,finish.tapeB,Aj,Bc⟩ ∧
  (∀ t≤2,Work (paid+t) start=some (W (R t),rows++texTwoTapeOriginalQuietReports R cur ord 0 t)) ∧
  (∀ t≤paid+2,∀ z rs,Work t start=some (z,rs) → ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) ∧
  (∀ t≤paid,∀ z rs,Work t start=some (z,rs) →
    Aj≤z.work.header.heads 0∧z.work.header.heads 0<Aj+Int.ofNat (K*2^exponent)∧
    Bc≤z.work.header.heads 1∧z.work.header.heads 1<Bc+Int.ofNat (SB*2^exponent)) ∧
  (∀ t≤paid,∀ z rs,Work t start=some (z,rs) →
    (∀ j,j<Aj∨Aj+Int.ofNat (K*2^exponent)≤j → z.work.tape (0,j)=start.work.tape (0,j))∧
    (∀ j,j<Bc∨Bc+Int.ofNat (SB*2^exponent)≤j → z.work.tape (1,j)=start.work.tape (1,j))∧
    (∀ j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j))))
end TwoTapes.Physical.Preparation
