module
public import WindowTexUnitSplitOriginalControl
public import WindowTexTwoTapeOriginalQuietWorkSegment
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

/-- Conditional local continuation of the fixed original program.
The hypotheses identify two literal rows of its actual old table S;
they do not assume a reached execution, report or tape equality.
The saved nonroot caller is read on the intervening physical B cell.
Both ticks use that one S, with the existing unit-split program and
the same finite control, source, coins, cursor, ordinal and latch. -/
theorem texOriginalNonrootTwoQuietCallerRows
    {q u a b v k g : Nat}
    (S : Table q a b) (zero returned peek : Fin q)
    (retAway : returned≠zero) (peekAway : peek≠zero)
    (code : Fin b→Fin 4) (resumeFor : Fin 4→Fin q)
    (saved : Fin 4) (nonroot : saved≠0)
    (retRow : ∀ x y, S returned x y=⟨peek,x,y,.stay,.left⟩)
    (peekRow : ∀ x y, code y≠0 →
      S peek x y=⟨resumeFor (code y),x,y,.stay,.right⟩)
    (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (fixed : Fin v) (c : Configuration q a b)
    (atReturn : c.state=returned)
    (caller : code (c.tapeB (c.headB-1))=saved)
    (ownsA ownsB : Int→Prop)
    (ownA : ownsA c.headA) (ownB : ownsB c.headB)
    (ownCode : ownsB (c.headB-1))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins : CoinTable) (ordinal coin cursor : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let P := texUnitSplitOriginalProgram S zero returned launch high unit
    let R := run S c
    let W (x : Configuration q a b) :=
      (⟨texTwoTapeOriginalConfig x (.working (.inl (x.state,fixed))) ordinal coin,cursor,latch⟩ :
        TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
          (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    R 1=⟨peek,c.tapeA,c.tapeB,c.headA,c.headB-1⟩ ∧
    R 2=⟨resumeFor saved,c.tapeA,c.tapeB,c.headA,c.headB⟩ ∧
    code ((R 1).tapeB (R 1).headB)=saved ∧
    (∀ t≤2, ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤2, texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (W c)=
      some (W (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) := by
  intro P R W
  have hold {n : Nat} (f : Int→Fin n) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases same : i=z <;> simp [overwrite,same]
  have first : R 1=⟨peek,c.tapeA,c.tapeB,c.headA,c.headB-1⟩ := by
    change step S c=_
    unfold step
    dsimp only
    have row : S c.state (c.tapeA c.headA) (c.tapeB c.headB)=
        ⟨peek,c.tapeA c.headA,c.tapeB c.headB,.stay,.left⟩ := by
      rw [atReturn]
      exact retRow _ _
    rw [row]
    change (⟨peek,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+(-1)⟩ :
        Configuration q a b)=_
    rw [hold,hold,Int.add_zero]
    have offset : c.headB+(-1)=c.headB-1 := by omega
    rw [offset]
  have second : R 2=⟨resumeFor saved,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
    change step S (R 1)=_
    rw [first]
    let middle : Configuration q a b := ⟨peek,c.tapeA,c.tapeB,c.headA,c.headB-1⟩
    have nonzero : code (c.tapeB (c.headB-1))≠0 := by
      rw [caller]
      exact nonroot
    have row : S middle.state (middle.tapeA middle.headA) (middle.tapeB middle.headB)=
        ⟨resumeFor saved,c.tapeA c.headA,c.tapeB (c.headB-1),.stay,.right⟩ := by
      change S peek (c.tapeA c.headA) (c.tapeB (c.headB-1))=_
      rw [peekRow _ _ nonzero,caller]
    change step S middle=_
    unfold step
    dsimp only
    rw [row]
    change (⟨resumeFor saved,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB (c.headB-1) (c.tapeB (c.headB-1)),c.headA+0,c.headB-1+1⟩ :
        Configuration q a b)=_
    have back : c.headB-1+1=c.headB := by omega
    rw [hold,hold,Int.add_zero,back]
  have readback : code ((R 1).tapeB (R 1).headB)=saved := by
    rw [first]
    exact caller
  have lease : ∀ t≤2,ownsA (R t).headA ∧ ownsB (R t).headB := by
    intro t ht
    have times : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases times with rfl | rfl | rfl
    · exact ⟨ownA,ownB⟩
    · rw [first]
      exact ⟨ownA,ownCode⟩
    · rw [second]
      exact ⟨ownA,ownB⟩
  refine ⟨first,second,readback,lease,?_⟩
  intro t ht
  let ctrl (n : Nat) : TexUnitSplitControl q u v k g := .inl ((R n).state,fixed)
  have rows (n : Nat) (_ : 0≤n) (hn : n<0+t) :
      let x := R n
      P.asks (ctrl n) (texTwoTapeOriginalScan x)=false ∧
      P.workTick (ctrl n) (texTwoTapeOriginalScan x) none=
        texTwoTapeOriginalRow (S x.state (x.tapeA x.headA) (x.tapeB x.headB))
          (fun _=>ctrl (n+1)) none := by
    intro x
    have away : x.state≠zero := by
      change (R n).state≠zero
      have times : n=0 ∨ n=1 := by omega
      rcases times with rfl | rfl
      · change c.state≠zero
        rw [atReturn]
        exact retAway
      · rw [first]
        exact peekAway
    have old := texUnitSplitOriginalOldRow S zero returned x.state launch high unit fixed x rfl away
    have eq : texTwoTapeOriginalRow (Reply := Fin k → Fin g) (S x.state (x.tapeA x.headA) (x.tapeB x.headB))
        (fun next=>.inl (next,fixed)) none =
      texTwoTapeOriginalRow (Reply := Fin k → Fin g) (S x.state (x.tapeA x.headA) (x.tapeB x.headB))
        (fun _=>ctrl (n+1)) none := by
      rfl
    exact ⟨old.1,old.2.trans eq⟩
  have actual := texTwoTapeOriginalQuietWorkSegment P S c ctrl source coins ordinal coin cursor latch
    0 t rows
  change texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (W c)=
    some (W (R (0+t)),texTwoTapeOriginalQuietReports R cursor ordinal 0 t) at actual
  rw [Nat.zero_add] at actual
  exact actual

end TwoTapes.Physical.Preparation
