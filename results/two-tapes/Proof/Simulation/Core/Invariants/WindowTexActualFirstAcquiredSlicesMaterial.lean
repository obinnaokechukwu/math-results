module
public import WindowTexActualFirstStrictReturnSlicesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual acquired first-parent ingress prefix plus its same
strict-child/caller/reset slices. These are literal Work runs and
physical words of one selected measured witness, not an independent
child selection from relative evidence. -/
def TexActualFirstAcquiredSlicesMaterial {q u v a b k g:Nat}{OA:Type}
    (S:Table q a b) (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (read:Fin b → Fin k → Fin g) (marked:Fin b → Fin k → Bool)
    (permanentA:Option (TexTwoTapeOriginalWord a b) → OA)
    (Aj Bc:Int) (exponent K SB prePaid paid resetPaid:Nat)
    (parent child finish:Configuration q a b) (ctrl virt:Fin v)
    (ordinal coin cursor ord co cur:Nat) (latch lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical out:TexActualVirtualRecordMaterial k g)
    (rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)))
    (ownsA ownsB:Int → Prop):Prop:=
  let R:=run S parent
  let wrap:=fun c:Configuration q a b=>texActualNonrootPhysicalWrap (u:=u) c ctrl ordinal coin cursor latch
  let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
  child=R prePaid ∧
  (∀ t≤prePaid,Work t (wrap parent)=some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) ∧
  (∀ t≤prePaid,∀ z rs,Work t (wrap parent)=some (z,rs) → ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) ∧
  TexActualFirstStrictReturnSlicesMaterial S P source coins read marked permanentA Aj Bc exponent K SB paid resetPaid
    child finish ctrl virt ordinal coin cursor ord co cur latch lat logical out rows ownsA ownsB
end TwoTapes.Physical.Preparation
