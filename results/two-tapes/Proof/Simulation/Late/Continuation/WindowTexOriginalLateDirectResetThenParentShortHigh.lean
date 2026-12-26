module
public import WindowTexOriginalLateDirectActuallyClearsWholeSlotAndRewinds
public import WindowTexOriginalLateDirectActuallyReachesParentShortHigh
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual post-return positioning. The whole selected slot is cleared
and rewound before two paid B echoes cross the caller instruction
leftward. None of the child shelf or A donor fields is used to find the
parent's short high. -/
theorem texOriginalLateDirectResetThenParentShortHigh {a b raw : Nat}
    (low high : Fin a → Bool) (put : Fin a → Fin a) (old : Fin a → Fin raw)
    (keep : ∀ x,old (put x)=old x) (holdLow : ∀ x,low (put x)=low x)
    (c : Configuration 2 a b) (entry : c.state=0) (Bc : Int) (atBc : c.headB=Bc)
    (width : Nat) (pos : 0<width)
    (hiChart : ∀ i<width,high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=width))
    (loChart : ∀ i<width,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB grant : Int → Prop)
    (lease : ∀ i<width,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (park : ownsB c.headB) (twoLease : ∀ i≤2,ownsB (Bc-Int.ofNat i)) :
    let wipe := texReturnedSlotClearTable (b:=b) high put
    let rewind := texOriginalWritebackParkedALeftTable (b:=b) low
    let reset := phaseSpliceTable wipe rewind (1 : Fin 2) (0 : Fin 2)
    let R := run reset (phaseSpliceOldCfg 2 c)
    let paid := width+width
    let y := R paid
    let enter := phaseSpliceNewMode 2 (1 : Fin 2)
    let T := phaseSpliceTable reset texOriginalLateDirectTwoPaidBackToShortHigh enter (0 : Fin 3)
    let Q := run T (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c))
    let z := Q (paid+2)
    (∀ t≤paid,Q t=phaseSpliceOldCfg 3 (R t)) ∧
    (∀ t<paid+2,(Q t).state≠phaseSpliceNewMode 4 (2 : Fin 3)) ∧
    z=⟨phaseSpliceNewMode 4 (2 : Fin 3),y.tapeA,c.tapeB,c.headA,Bc-2⟩ ∧
    (∀ i<width,z.tapeA (c.headA+Int.ofNat i)=put (c.tapeA (c.headA+Int.ofNat i))) ∧
    (∀ w,old (z.tapeA w)=old (c.tapeA w)) ∧
    ∀ t≤paid+2,ownsA (Q t).headA ∧ ownsB (Q t).headB := by
  intro wipe rewind reset R paid y enter T Q z
  obtain ⟨first,hit,ha,hb,held,written,rawProtected,visits⟩ :=
    texOriginalLateDirectActuallyClearsWholeSlotAndRewinds low high put old keep holdLow c entry width pos
      hiChart loChart ownsA ownsB grant lease park
  let x := phaseSpliceView (0 : Fin 3) y
  have aOwn : ownsA x.headA := (visits paid (Nat.le_refl _)).1
  have newB : x.headB=Bc := hb.trans atBc
  have next := texOriginalLateDirectActuallyReachesParentShortHigh x rfl Bc newB ownsA ownsB aOwn twoLease
  obtain ⟨preRun,post⟩ := runPhaseSpliceAtFirst reset texOriginalLateDirectTwoPaidBackToShortHigh enter
    (0 : Fin 3) (phaseSpliceOldCfg 2 c) paid hit first
  have after (i : Nat) : Q (paid+(i+1))=phaseSpliceNewCfg 4
      (run texOriginalLateDirectTwoPaidBackToShortHigh x (i+1)) := post i
  have endEq : z=⟨phaseSpliceNewMode 4 (2 : Fin 3),y.tapeA,c.tapeB,c.headA,Bc-2⟩ := by
    have e := (after 1).trans (congrArg (phaseSpliceNewCfg 4) next.2.1)
    change z=⟨phaseSpliceNewMode 4 (2 : Fin 3),y.tapeA,y.tapeB,y.headA,Bc-2⟩ at e
    rw [ha,held] at e
    exact e
  refine ⟨preRun,?_,endEq,?_,?_,?_⟩
  · intro t cap eq
    by_cases h : t≤paid
    · have preEq : Q t=phaseSpliceOldCfg 3 (R t) := preRun t h
      rw [preEq] at eq
      have v := congrArg Fin.val eq
      change (R t).state.val=4+2 at v
      have bound := (R t).state.isLt
      omega
    · let i := t-paid-1
      have tick : paid+(i+1)=t := by dsimp [i]; omega
      have small : i+1<2 := by dsimp [i]; omega
      have e := after i
      rw [tick] at e
      rw [e] at eq
      apply next.1 (i+1) small
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  · intro i h
    rw [endEq]
    exact written i h
  · intro w
    rw [endEq]
    exact rawProtected w
  · intro t cap
    by_cases h : t≤paid
    · have preEq : Q t=phaseSpliceOldCfg 3 (R t) := preRun t h
      rw [preEq]
      exact visits t h
    · let i := t-paid-1
      have tick : paid+(i+1)=t := by dsimp [i]; omega
      have bound : i+1≤2 := by dsimp [i]; omega
      have e := after i
      rw [tick] at e
      rw [e]
      exact next.2.2 (i+1) bound

end TwoTapes.Physical.Preparation
