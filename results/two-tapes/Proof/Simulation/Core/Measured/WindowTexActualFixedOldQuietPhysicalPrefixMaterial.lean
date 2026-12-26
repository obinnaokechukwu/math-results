module
public import WindowTexUnitSplitOriginalControl
public import WindowTexTwoTapeOriginalQuietWorkSegment
public import WindowTexActualWrappedFrameReturnMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual old branch of the one fixed split program is
a deterministic quiet physical step at every nonzero bank mode.
Consequently every prefix of an actually measured physical
segment which avoids the unit launch has the literal same paid
Work run and real quiet report list. No per-tick Work rows,
hypothetical trailing end-state or external result is assumed.
This extends the already native two-paid caller argument to
arbitrary actual prefix clocks, including startup and parent
physical preparation before each strict child. -/
theorem texActualFixedOldQuietPhysicalPrefixMaterial
    {q u a b v k g : Nat}
    (S : Table q a b) (zero returned : Fin q)
    (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (fixed : Fin v) (c : Configuration q a b)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins : CoinTable) (ordinal coin cursor paid : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (away : ∀ t<paid,(run S c t).state≠zero) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let R:=run S c
    let W (x : Configuration q a b):=texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    ∀ t≤paid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (W c)=
      some (W (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t) := by
  intro P R W t ht
  let ctrl (n : Nat) : TexUnitSplitControl q u v k g := .inl ((R n).state,fixed)
  have rows (n : Nat) (_ : 0≤n) (hn : n<0+t) :
    let x:=R n
    P.asks (ctrl n) (texTwoTapeOriginalScan x)=false ∧
      P.workTick (ctrl n) (texTwoTapeOriginalScan x) none=
        texTwoTapeOriginalRow (S x.state (x.tapeA x.headA) (x.tapeB x.headB))
          (fun _=>ctrl (n+1)) none := by
    intro x
    have safe : x.state≠zero := away n (Nat.lt_of_lt_of_le (by simpa only [Nat.zero_add] using hn) ht)
    have old:=texUnitSplitOriginalOldRow S zero returned x.state launch high unit fixed x rfl safe
    have eq : texTwoTapeOriginalRow (Reply := Fin k→Fin g) (S x.state (x.tapeA x.headA) (x.tapeB x.headB))
        (fun next=>.inl (next,fixed)) none =
      texTwoTapeOriginalRow (Reply := Fin k→Fin g) (S x.state (x.tapeA x.headA) (x.tapeB x.headB))
        (fun _=>ctrl (n+1)) none := by rfl
    exact ⟨old.1,old.2.trans eq⟩
  have actual:=texTwoTapeOriginalQuietWorkSegment P S c ctrl source coins ordinal coin cursor latch 0 t rows
  change texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (W c)=
    some (W (R (0+t)),texTwoTapeOriginalQuietReports R cursor ordinal 0 t) at actual
  rw [Nat.zero_add] at actual
  exact actual

end TwoTapes.Physical.Preparation
