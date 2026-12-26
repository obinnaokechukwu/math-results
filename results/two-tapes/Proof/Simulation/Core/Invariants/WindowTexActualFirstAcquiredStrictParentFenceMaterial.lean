module
public import WindowTexActualStrictChildThroughCallerParentFenceMaterial
public import WindowTexActualFirstAcquiredSlicesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual strict child and its two genuine caller ticks remain
inside the parent's leased rectangle, preserve the original parent
header (strictly outside the child) and permanent A, and cannot be
the parent returned configuration at the distinct Bp.  The actual
paid child rectangle and actual caller rows are those exported by
the selected strict receipt, not assumed future observations. -/
theorem texActualFirstAcquiredStrictParentFenceMaterial
    {q u v a b k g : Nat} {OA : Type}
    (S : Table q a b) (zero returned : Fin q) (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (token first last : Fin b→Bool) (permanentA : Option (TexTwoTapeOriginalWord a b)→OA)
    (parentA parentB Aj Bc : Int) (K SB L exponent s prePaid paid resetPaid : Nat)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (parent child finish : Configuration q a b)
    (ctrl virt : Fin v) (ordinal coin cursor ord co cur : Nat)
    (latch lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (origin : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (ownsA ownsB : Int→Prop)
    (insideA : parentA≤Aj ∧ Aj+Int.ofNat (K*2^exponent)≤parentA+Int.ofNat (K*L))
    (insideB : parentB<Bc-1 ∧ Bc+Int.ofNat (SB*2^exponent)≤parentB+Int.ofNat (SB*L))
    (headerBelow : ∀ i<s,parentB+Int.ofNat i<Bc) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let start:=texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch
    let _R:=run S finish
    let _W:=fun x:Configuration q a b=>texActualNonrootPhysicalWrap (u:=u) x virt ord co cur lat
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord a b)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    ∀ logical out : TexActualVirtualRecordMaterial k g,
    TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA Aj Bc exponent K SB prePaid paid resetPaid
      parent child finish ctrl virt ordinal coin cursor ord co cur latch lat logical out rows ownsA ownsB →
    (∀ i<s,headerObserve (start.work.tape (1,parentB+Int.ofNat i))=headerObserve (origin.work.tape (1,parentB+Int.ofNat i))) →
    (∀ j,permanentA (start.work.tape (0,j))=permanentA (origin.work.tape (0,j))) →
    ∀ t≤paid+2,∀ z rs,Work t start=some (z,rs)→
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) ∧
        parentA≤z.work.header.heads 0∧z.work.header.heads 0<parentA+Int.ofNat (K*L)∧
        parentB≤z.work.header.heads 1∧z.work.header.heads 1<parentB+Int.ofNat (SB*L)) ∧
      (∀ i<s,headerObserve (z.work.tape (1,parentB+Int.ofNat i))=headerObserve (origin.work.tape (1,parentB+Int.ofNat i))) ∧
      (∀ j,permanentA (z.work.tape (0,j))=permanentA (origin.work.tape (0,j))) ∧
      ¬TexActualWrappedFrameAtReturned returned parentA parentB z := by
  intro P start R _W Work headerObserve logical out acquired enteredHeader enteredPermanent
  obtain ⟨_,_,_,slices⟩:=acquired
  obtain ⟨childWork,_caller,_reset,_childExit,_strictExit,one,two,joined,allOwn,rectangle,rawPrefix⟩:=slices
  exact texActualStrictChildThroughCallerParentFenceMaterial S zero returned (R 1).state (R 2).state launch high unit
    source coins token first last permanentA parentA parentB Aj Bc K SB L (2^exponent) s paid child finish
    ctrl virt ordinal coin cursor ord co cur latch lat rows origin ownsA ownsB insideA insideB headerBelow
    childWork one two joined allOwn rectangle
    (fun t ht z rs actual=>⟨(rawPrefix t ht z rs actual).2.1,(rawPrefix t ht z rs actual).2.2⟩)
    enteredHeader enteredPermanent

end TwoTapes.Physical.Preparation
