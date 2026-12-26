module
public import WindowTexOriginalOwnedSlotCounterAdvanceRows
public import WindowUnaryConsumedPackedCodec
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- An independent time-zero counter layer around the entire protected
old B word. Its inner low bit is the digit; its outer low/high are the
arithmetic delimiters. Original short-ruler guides remain in the raw
word, not in either of these two new layers. -/
def texDedicatedSlotCounterLens {b : Nat} (hb : 0<b) :
    TexSlotCounterLens (ConsumedPackedB b) b where
  digit := consumedPackedCount hb
  put := consumedPackedMark hb
  lo := fun w => rulerLowBit (unitRulerBits w)
  hi := fun w => rulerHighBit (unitRulerBits w)
  oldWord := consumedPackedKeepB hb
  digitPut := fun w v => (consumedPackedMarkFields hb w v).2.1
  loPut := by intro w v; rw [consumedPackedMarkOuter hb w v]
  hiPut := by intro w v; rw [consumedPackedMarkOuter hb w v]
  oldPut := fun w v => (consumedPackedMarkFields hb w v).1

def texSmallFourSlotAuthorWord {b : Nat} (hb : 0<b) (w : Fin (ConsumedPackedB b))
    (lo hi : Bool) : Fin (ConsumedPackedB b) :=
  unitRulerPack (consumedInnerPositive b hb) (consumedPackedInner hb (consumedPackedMark hb w false))
    (rulerTwoBits lo hi)

theorem texSmallFourSlotAuthorWordFields {b : Nat} (hb : 0<b) (w : Fin (ConsumedPackedB b))
    (lo hi : Bool) :
    let L := texDedicatedSlotCounterLens hb
    let z := texSmallFourSlotAuthorWord hb w lo hi
    L.oldWord z=L.oldWord w ∧ L.digit z=false ∧ L.lo z=lo ∧ L.hi z=hi := by
  intro L z
  let cleared := consumedPackedMark hb w false
  have fields := unitRulerPackFields (consumedInnerPositive b hb) (consumedPackedInner hb cleared)
    (rulerTwoBits lo hi)
  have inner : consumedPackedInner hb z=consumedPackedInner hb cleared := fields.1
  have outer : unitRulerBits z=rulerTwoBits lo hi := fields.2
  have bits := rulerTwoBitsRead lo hi
  refine ⟨?_,?_,?_,?_⟩
  · change unitRulerOld hb (consumedPackedInner hb z)=consumedPackedKeepB hb w
    rw [inner]
    exact (consumedPackedMarkFields hb w false).1
  · change rulerLowBit (unitRulerBits (consumedPackedInner hb z))=false
    rw [inner]
    exact (consumedPackedMarkFields hb w false).2.1
  · change rulerLowBit (unitRulerBits z)=lo
    rw [outer]
    exact bits.1
  · change rulerHighBit (unitRulerBits z)=hi
    rw [outer]
    exact bits.2

/-- Exact finite special author when the original scale s=2 has u=2
and m=1. The actual singleton short high is the initial B position.
It writes high and zero there, moves left, then writes low and zero
at the immediately preceding separately owned cell. -/
def texSmallFourSlotAuthorTable {a b : Nat} (hb : 0<b) : Table 3 a (ConsumedPackedB b) :=
  fun q x y =>
    if q=0 then ⟨1,x,texSmallFourSlotAuthorWord hb y false true,.stay,.left⟩
    else if q=1 then ⟨2,x,texSmallFourSlotAuthorWord hb y true false,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩

private theorem texSmallFourSlotEcho {b : Nat} (t : Int → Fin b) (i : Int) :
    overwrite t i (t i)=t := by
  funext j
  by_cases same : j=i
  · subst j
    simp [overwrite]
  · simp [overwrite,same]

/-- The real two paid writer rows of the finite arithmetic author.
The input explicitly provides the parent's two dedicated writable
cells; deriving that lease from the original e=0 caller's local-area
installer is not part of this theorem. No raw caller opcode is read
or written, even when both delimiter words carry arbitrary old data. -/
theorem texSmallFourSlotAuthorActualTwoCells {a b : Nat} (hb : 0<b)
    (c : Configuration 3 a (ConsumedPackedB b)) (start : c.state=0)
    (D : Int) (atHigh : c.headB=D+19)
    (ownsA ownsB arithB : Int → Prop) (parked : ownsA c.headA)
    (highLease : ownsB (D+19) ∧ arithB (D+19))
    (lowLease : ownsB (D+18) ∧ arithB (D+18)) :
    let T := texSmallFourSlotAuthorTable (a:=a) hb
    let r := run T c
    let z := r 2
    let F := texDedicatedSlotCounterLens hb
    z.state=2 ∧ z.headA=c.headA ∧ z.headB=D+18 ∧ z.tapeA=c.tapeA ∧
    (∀ i≤2, ownsA (r i).headA ∧ ownsB (r i).headB) ∧
    (∀ i<2, arithB (r i).headB) ∧
    (∀ i<2, let w := z.tapeB ((D+18)+Int.ofNat i)
      F.digit w=false ∧ F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=2)) ∧
    (∀ p, F.oldWord (z.tapeB p)=F.oldWord (c.tapeB p)) ∧
    (∀ p, p≠D+18 → p≠D+19 → z.tapeB p=c.tapeB p) := by
  intro T r z F
  let high := D+19
  let low := D+18
  let highWord := texSmallFourSlotAuthorWord hb (c.tapeB high) false true
  let lowWord := texSmallFourSlotAuthorWord hb (c.tapeB low) true false
  let afterHigh : Configuration 3 a (ConsumedPackedB b) :=
    ⟨1,c.tapeA,overwrite c.tapeB high highWord,c.headA,low⟩
  let afterLow : Configuration 3 a (ConsumedPackedB b) :=
    ⟨2,c.tapeA,overwrite (overwrite c.tapeB high highWord) low lowWord,c.headA,low⟩
  have highStep : r 1=afterHigh := by
    change step T c=_
    unfold step T texSmallFourSlotAuthorTable
    dsimp only
    rw [ite_eq_left start]
    change (⟨1,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB c.headB (texSmallFourSlotAuthorWord hb (c.tapeB c.headB) false true),
      c.headA+0,c.headB-1⟩ : Configuration 3 a (ConsumedPackedB b))=_
    rw [texSmallFourSlotEcho,Int.add_zero,atHigh]
    have address : D+19-1=low := by dsimp [low]; omega
    rw [address]
  have separate : low≠high := by dsimp [low,high]; omega
  have lowRaw : afterHigh.tapeB low=c.tapeB low := by
    change overwrite c.tapeB high highWord low=c.tapeB low
    simp only [overwrite,ite_eq_right separate]
  have last : z=afterLow := by
    change step T (r 1)=_
    rw [highStep]
    unfold step T texSmallFourSlotAuthorTable
    dsimp only
    have one : afterHigh.state=1 := rfl
    have nz : afterHigh.state≠0 := by
      rw [one]
      decide
    rw [ite_eq_right nz,ite_eq_left one]
    change (⟨2,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite afterHigh.tapeB low (texSmallFourSlotAuthorWord hb (afterHigh.tapeB low) true false),
      c.headA+0,low+0⟩ : Configuration 3 a (ConsumedPackedB b))=_
    rw [lowRaw,texSmallFourSlotEcho,Int.add_zero,Int.add_zero]
  rw [last]
  have finalLow : afterLow.tapeB low=lowWord := by
    change overwrite (overwrite c.tapeB high highWord) low lowWord low=lowWord
    simp only [overwrite,ite_true]
  have finalHigh : afterLow.tapeB high=highWord := by
    change overwrite (overwrite c.tapeB high highWord) low lowWord high=highWord
    simp only [overwrite,ite_eq_right (Ne.symm separate),ite_true]
  have gotLow := texSmallFourSlotAuthorWordFields hb (c.tapeB low) true false
  have gotHigh := texSmallFourSlotAuthorWordFields hb (c.tapeB high) false true
  have off (p : Int) (lo : p≠low) (hi : p≠high) : afterLow.tapeB p=c.tapeB p := by
    change overwrite (overwrite c.tapeB high highWord) low lowWord p=c.tapeB p
    simp only [overwrite,ite_eq_right lo,ite_eq_right hi]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · intro i within
    have indexCases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases indexCases with zero | one | two
    · subst i
      change ownsA c.headA ∧ ownsB c.headB
      rw [atHigh]
      exact ⟨parked,highLease.1⟩
    · subst i
      rw [highStep]
      exact ⟨parked,lowLease.1⟩
    · subst i
      have fin : r 2=afterLow := last
      rw [fin]
      exact ⟨parked,lowLease.1⟩
  · intro i within
    have indexCases : i=0 ∨ i=1 := by omega
    rcases indexCases with zero | one
    · subst i
      change arithB c.headB
      rw [atHigh]
      exact highLease.2
    · subst i
      rw [highStep]
      exact lowLease.2
  · intro i within
    have indexCases : i=0 ∨ i=1 := by omega
    rcases indexCases with zero | one
    · subst i
      have position : D+18+Int.ofNat 0=low := by
        change (D+18)+(0 : Int)=D+18
        exact Int.add_zero _
      rw [position,finalLow]
      exact gotLow.2
    · subst i
      have position : D+18+Int.ofNat 1=high := by dsimp [high]; omega
      rw [position,finalHigh]
      exact gotHigh.2
  · intro p
    by_cases l : p=low
    · subst p
      rw [finalLow]
      exact gotLow.1
    · by_cases h : p=high
      · subst p
        rw [finalHigh]
        exact gotHigh.1
      · rw [off p l h]
  · exact off

end TwoTapes.Physical.Preparation
