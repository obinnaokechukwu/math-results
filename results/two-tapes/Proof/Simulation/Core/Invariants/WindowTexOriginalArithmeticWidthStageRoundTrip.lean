module
public import WindowTexOriginalArithmeticWidthStageMeasured
public import WindowTexCounterAuthorUnequalTwoRewind
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem widthStageActiveRight {a b pa pb tag : Nat}
    (ha : 0<a) {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p:=tag) U)
    (q : Fin 4) (x : Fin (UnitRulerB a)) (y : Fin b)
    (live : q≠3) (notHeaderEnd : U.last (U.keepB y)=false) :
    let row := texOriginalWidthStageTable ha S q x y
    row.state≠3 ∧ row.moveB=.right ∧ row.writeB=y := by
  intro row
  by_cases initial : q=0
  · have exactRow : row=⟨if S.last y then 1 else 0,x,y,.stay,.right⟩ := by
      change texOriginalWidthStageTable ha S q x y=_
      rw [initial]
      exact texOriginalWidthStageSeekRow ha S x y
    rw [exactRow]
    cases observed : S.last y
    · exact ⟨(by decide : (0 : Fin 4)≠3),rfl,rfl⟩
    · exact ⟨(by decide : (1 : Fin 4)≠3),rfl,rfl⟩
  · have pool : q=1 ∨ q=2 := by
      have v := q.isLt
      have nz : q.val≠0 := fun h => initial (Fin.ext h)
      have nl : q.val≠3 := fun h => live (Fin.ext h)
      have vals : q.val=1 ∨ q.val=2 := by omega
      rcases vals with one | two
      · exact Or.inl (Fin.ext one)
      · exact Or.inr (Fin.ext two)
    have shape := texOriginalWidthStageCopyRow ha S q pool x y
    dsimp only at shape
    have exactRow : row=⟨2,texOriginalWidthStagePut ha x (decide (q=1)) false,
        y,.right,.right⟩ := by
      change texOriginalWidthStageTable ha S q x y=_
      rw [shape,notHeaderEnd]
      rfl
    rw [exactRow]
    exact ⟨(by decide : (2 : Fin 4)≠3),rfl,rfl⟩

private theorem widthStageBAdvance (B : Int) (i : Nat) :
    unaryCountAddress B (i+1)=unaryCountAddress B i+1 := by
  have cast : Int.ofNat (i+1)=Int.ofNat i+(1 : Int) := Int.natCast_add i 1
  change B+Int.ofNat (i+1)=B+Int.ofNat i+1
  rw [cast,Int.add_assoc]

private theorem widthStageBEcho {b : Nat} (t : Int → Fin b) (z : Int) :
    overwrite t z (t z)=t := by
  funext p
  by_cases same : p=z
  · subst p
    simp only [overwrite,ite_true]
  · simp only [overwrite,ite_eq_right same]

/-- No proper paid prefix has reached the stage terminal. The actual B
head moves one right in each prefix before its genuine old high and
never consults a word outside the original s-cell header. -/
theorem texOriginalWidthStageNoEarlyTerminal {a b pa pb tag : Nat}
    (ha : 0<a) {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p:=tag) U) (s : Nat)
    (c : Configuration 4 (UnitRulerB a) b) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s) :
    let R := run (texOriginalWidthStageTable ha S) c
    ∀ i<s, (R i).state≠3 ∧ (R i).headB=unaryCountAddress c.headB i ∧ (R i).tapeB=c.tapeB := by
  intro R i inside
  induction i with
  | zero =>
    change c.state≠3 ∧ c.headB=c.headB+(0:Int) ∧ c.tapeB=c.tapeB
    rw [entry,Int.add_zero]
    exact ⟨by decide,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨mode,atB,rawB⟩ := ih (by omega)
    let x := R i
    let q := x.state
    let aWord := x.tapeA x.headA
    let bWord := x.tapeB x.headB
    have seat : bWord=c.tapeB (unaryCountAddress c.headB i) := by
      change (R i).tapeB (R i).headB=_
      rw [atB,rawB]
    have last : U.last (U.keepB bWord)=false := by
      rw [seat]
      exact (header i (by omega)).2.2.trans (decide_eq_false_iff_not.mpr (by omega))
    let row := texOriginalWidthStageTable ha S q aWord bWord
    obtain ⟨lives,moves,echo⟩ := widthStageActiveRight ha S q aWord bWord mode last
    have moves' : row.moveB=.right := moves
    have echo' : row.writeB=x.tapeB x.headB := echo
    change row.state≠3 ∧ x.headB+row.moveB.delta=unaryCountAddress c.headB (i+1) ∧
      overwrite x.tapeB x.headB row.writeB=c.tapeB
    rw [echo',widthStageBEcho,moves']
    exact ⟨lives,by
      change x.headB+1=unaryCountAddress c.headB (i+1)
      rw [show x.headB=unaryCountAddress c.headB i from atB,widthStageBAdvance],rawB⟩

/-- The fixed stage bank plus two actual protected returns. A returns in
u paid ticks with B parked at the original high, then B in s paid ticks
with A parked at the fresh low. No stationary clock is discounted.
The source original header and corrected extent are explicit inputs
until the separate original absolute mount connects their provenance. -/
theorem texOriginalWidthStageThroughPaidRoundTrip {a b pa pb tag : Nat}
    (ha : 0<a) {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p:=tag) U) (s e : Nat) (positive : 0<e) (strict : e<s)
    (c : Configuration 4 (UnitRulerB a) b) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s) (short : literalShortExtent S c.headB c.tapeB e)
    (ownsA ownsB stage : Int → Prop)
    (read : ∀ i<s, ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<s-e, ownsA (unaryCountAddress c.headA i) ∧ stage (unaryCountAddress c.headA i)) :
    let u := s-e
    let markA := fun x : Fin (UnitRulerB a) => rulerLowBit (unitRulerBits x)
    let markB := fun y : Fin b => U.first (U.keepB y)
    let bank := texOriginalWidthStageTable ha S
    let rewind := unaryShortTwoRewindTable markA markB
    let R := run (phaseSpliceTable bank rewind (3 : Fin 4) (0 : Fin 4)) (phaseSpliceOldCfg 4 c)
    let duration := s+(u+s)
    let out := R duration
    duration≤3*s ∧
    (∀ t<duration, (R t).state≠phaseSpliceNewMode 4 (3 : Fin 4)) ∧
    out.state=phaseSpliceNewMode 4 (3 : Fin 4) ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧
    out.tapeB=c.tapeB ∧
    (∀ i<u, let z := unaryCountAddress c.headA i
      stage z ∧ rulerLowBit (unitRulerBits (out.tapeA z))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (out.tapeA z))=decide (i+1=u)) ∧
    (∀ z, unitRulerOld ha (out.tapeA z)=unitRulerOld ha (c.tapeA z)) ∧
    (∀ z, (∀ i<u, z≠unaryCountAddress c.headA i) → out.tapeA z=c.tapeA z) := by
  intro u markA markB bank rewind R duration out
  obtain ⟨atMode,atA,atB,owned,paint,rawA,offA⟩ :=
    texOriginalWidthStageActualScan ha S s e positive strict c entry header short ownsA ownsB stage read write
  let x := run bank c s
  let localSeed : Configuration 2 (UnitRulerB a) b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  let home := run rewind (phaseSpliceOldCfg 2 localSeed)
  have first (t : Nat) (ht : t<s) : (run bank c t).state≠3 :=
    (texOriginalWidthStageNoEarlyTerminal ha S s c entry header t ht).1
  have xB : x.tapeB=c.tapeB := (owned s (Nat.le_refl _)).2.2
  have uPos : 0<u := by dsimp [u]; omega
  have sPos : 0<s := by omega
  have lowA (i : Nat) (within : i<u) :
      markA (localSeed.tapeA (c.headA+Int.ofNat i))=decide (i=0) :=
    (paint i within).2.2.1
  have lowB (i : Nat) (within : i<s) :
      markB (localSeed.tapeB (c.headB+Int.ofNat i))=decide (i=0) := by
    change U.first (U.keepB (x.tapeB (unaryCountAddress c.headB i)))=decide (i=0)
    rw [xB]
    exact (header i within).2.1
  have grantA (i : Nat) (within : i<u) : ownsA (c.headA+Int.ofNat i) := (write i within).1
  obtain ⟨_,back,rewindEarly,done,homeA,homeB⟩ :=
    texCounterAuthorUnequalTwoRewind markA markB localSeed c.headA c.headB u s uPos sPos rfl
      atA atB lowA lowB ownsA ownsB grantA read
  have beforeEnd := runPhaseSpliceAtFirst bank rewind (3 : Fin 4) (0 : Fin 4) c s atMode first
  have after (i : Nat) (active : 0<i) : R (s+i)=phaseSpliceNewCfg 4 (home i) := by
    have exactStep := beforeEnd.2 (i-1)
    rw [show i-1+1=i by omega] at exactStep
    exact exactStep
  have terminal : out=phaseSpliceNewCfg 4 (home (u+s)) := after (u+s) (by omega)
  have packedA : (home (u+s)).tapeA=x.tapeA := (back s sPos (Nat.le_refl _)).2.2.1
  have packedB : (home (u+s)).tapeB=x.tapeB := (back s sPos (Nat.le_refl _)).2.2.2.1
  have notEarly (t : Nat) (inside : t<duration) :
      (R t).state≠phaseSpliceNewMode 4 (3 : Fin 4) := by
    intro bad
    by_cases old : t≤s
    · have earlier : R t=phaseSpliceOldCfg 4 (run bank c t) := beforeEnd.1 t old
      rw [earlier] at bad
      have val := congrArg Fin.val bad
      change (run bank c t).state.val=4+3 at val
      have bound := (run bank c t).state.isLt
      omega
    · let j := t-s
      have paid : 0<j := by dsimp [j]; omega
      have clock : t=s+j := by dsimp [j]; omega
      have inside' : j<u+s := by dsimp [duration,j] at *; omega
      rw [clock,after j paid] at bad
      have val := congrArg Fin.val bad
      change 4+(home j).state.val=4+3 at val
      exact rewindEarly j inside' (Fin.ext (Nat.add_left_cancel val))
  refine ⟨?_,notEarly,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [duration,u]
    omega
  · rw [terminal]
    exact congrArg (phaseSpliceNewMode 4) done
  · rw [terminal]
    exact homeA
  · rw [terminal]
    exact homeB
  · rw [terminal]
    exact packedB.trans xB
  · intro i within z
    rw [terminal]
    change stage z ∧ rulerLowBit (unitRulerBits ((home (u+s)).tapeA z))=decide (i=0) ∧
      rulerHighBit (unitRulerBits ((home (u+s)).tapeA z))=decide (i+1=u)
    rw [packedA]
    exact (paint i within).2
  · intro z
    rw [terminal]
    change unitRulerOld ha ((home (u+s)).tapeA z)=_
    rw [packedA]
    exact rawA z
  · intro z off
    rw [terminal]
    change (home (u+s)).tapeA z=_
    rw [packedA]
    exact offA z off

end TwoTapes.Physical.Preparation
