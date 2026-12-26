module
public import WindowTexOriginalLateDirectResetThenParentShortHigh
public import WindowTexOriginalDirectActuallyClearsAndAuthorsRecordHigh
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- At the actual post-return short-high pose, reauthor the physical
destination stopping bit after the genuine whole-slot clear. The
parent's old B short marks remain the same raw words throughout. -/
theorem texOriginalLateDirectResetActuallyReauthorsRecordEndpoint {a b raw : Nat}
    (low high : Fin a → Bool) (put : Fin a → Fin a) (old : Fin a → Fin raw)
    (keep : ∀ x,old (put x)=old x) (holdLow : ∀ x,low (put x)=low x)
    (c : Configuration 2 a b) (entry : c.state=0) (Bc : Int) (atBc : c.headB=Bc)
    (width : Nat) (pos : 0<width)
    (hiChart : ∀ i<width,high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=width))
    (loChart : ∀ i<width,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB grant : Int → Prop)
    (lease : ∀ i<width,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (park : ownsB c.headB) (twoLease : ∀ i≤2,ownsB (Bc-Int.ofNat i))
    (m : Nat) (mPos : 0<m) (B0 : Int) (alignment : B0+Int.ofNat (m-1)=Bc-2)
    (shortLow shortHigh : Fin b → Bool)
    (shortChart : ∀ i<m,let w := c.tapeB (B0+Int.ofNat i);
      shortLow w=decide (i=0) ∧ shortHigh w=decide (i+1=m))
    (clear mark : Fin a → Fin a) (read : Fin a → Bool)
    (clearRead : ∀ x,read (clear x)=false) (markRead : ∀ x,read (mark x)=true)
    (clearKeep : ∀ x,old (clear x)=old x) (markKeep : ∀ x,old (mark x)=old x)
    (slot : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i)) :
    let wipe := texReturnedSlotClearTable (b:=b) high put
    let rewind := texOriginalWritebackParkedALeftTable (b:=b) low
    let reset := phaseSpliceTable wipe rewind (1 : Fin 2) (0 : Fin 2)
    let R := run reset (phaseSpliceOldCfg 2 c)
    let paid := width+width
    let _y := R paid
    let enter := phaseSpliceNewMode 2 (1 : Fin 2)
    let T := phaseSpliceTable reset texOriginalLateDirectTwoPaidBackToShortHigh enter (0 : Fin 3)
    let Q := run T (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c))
    let _z := Q (paid+2)

    let nav := texSlotKNavTable 4 (fun x _ _=>clear x) shortLow shortHigh
    let write := texOriginalDirectFinishFreshRecordHigh (b:=b) mark
    let author := phaseSpliceTable nav write (4 : Fin 5) (0 : Fin 3)
    let cut := paid+2
    let gate := phaseSpliceNewMode 4 (2 : Fin 3)
    let inlet := phaseSpliceOldMode 3 (0 : Fin 5)
    let totalTable := phaseSpliceTable T author gate inlet
    let V := run totalTable (phaseSpliceOldCfg 8 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c)))
    let total := cut+(4*m+2)
    let out := V total
    let done := phaseSpliceNewMode 7 (phaseSpliceNewMode 5 (2 : Fin 3))
    (∀ t≤cut,V t=phaseSpliceOldCfg 8 (Q t)) ∧
    (∀ t<total,(V t).state≠done) ∧ out.state=done ∧
    out.headA=c.headA+Int.ofNat (4*m) ∧ out.headB=texSlotKNavAnchor B0 m 4 ∧
    out.tapeB=c.tapeB ∧
    (∀ i≤4*m,read (out.tapeA (c.headA+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ w,old (out.tapeA w)=old (c.tapeA w)) ∧
    ∀ t≤total,ownsA (V t).headA ∧ ownsB (V t).headB := by
  intro wipe rewind reset R paid y enter T Q z nav write author cut gate inlet totalTable V total out done
  obtain ⟨_,first,endAt,_,kept,visits⟩ :=
    texOriginalLateDirectResetThenParentShortHigh low high put old keep holdLow c entry Bc atBc width pos
      hiChart loChart ownsA ownsB grant lease park twoLease
  let x := phaseSpliceView (0 : Fin 5) z
  have xA : x.headA=c.headA := congrArg Configuration.headA endAt
  have xB : x.headB=Bc-2 := congrArg Configuration.headB endAt
  have sameB : x.tapeB=c.tapeB := congrArg Configuration.tapeB endAt
  have actualAnchor : x.headB=texSlotKNavAnchor B0 m 0 := xB.trans alignment.symm
  have actualMarks (i : Nat) (cap : i<m) :
      let w := x.tapeB (B0+Int.ofNat i);
      shortLow w=decide (i=0) ∧ shortHigh w=decide (i+1=m) := by
    dsimp only
    rw [sameB]
    exact shortChart i cap
  have actualLease (i : Nat) (cap : i≤4*m) : ownsA (x.headA+Int.ofNat i) ∧ grant (x.headA+Int.ofNat i) := by
    rw [xA]
    exact slot i cap
  obtain ⟨localFirst,localMode,localA,localB,localTape,marks,localKept,_,localVisits⟩ :=
    texOriginalDirectActuallyClearsAndAuthorsRecordHigh clear mark read old clearRead markRead clearKeep markKeep
      shortLow shortHigh x B0 m mPos rfl actualAnchor actualMarks ownsA ownsB grant actualLease shortLease
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst T author gate inlet (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c))
    cut (congrArg Configuration.state endAt) first
  have start : phaseSpliceView inlet z=phaseSpliceOldCfg 3 x := rfl
  have after (i : Nat) (h : 0<i) :
      V (cut+i)=phaseSpliceNewCfg 7 (run author (phaseSpliceOldCfg 3 x) i) := by
    have e := post (i-1)
    rw [show i-1+1=i by omega,start] at e
    exact e
  have final : out=phaseSpliceNewCfg 7 (run author (phaseSpliceOldCfg 3 x) (4*m+2)) :=
    after _ (by omega)
  refine ⟨pre,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t cap eq
    by_cases h : t≤cut
    · have preEq : V t=phaseSpliceOldCfg 8 (Q t) := pre t h
      rw [preEq] at eq
      have w := congrArg Fin.val eq
      change (Q t).state.val=7+(phaseSpliceNewMode 5 (2 : Fin 3)).val at w
      have bound := (Q t).state.isLt
      omega
    · let i := t-cut
      have tick : cut+i=t := by dsimp [i]; omega
      have e := after i (by dsimp [i]; omega)
      rw [tick] at e
      rw [e] at eq
      apply localFirst i (by change t<cut+(4*m+2) at cap; dsimp [i]; omega)
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  · rw [final]
    exact congrArg (phaseSpliceNewMode 7) localMode
  · rw [final]
    exact localA.trans (congrArg (fun w : Int=>w+Int.ofNat (4*m)) xA)
  · rw [final]
    exact localB
  · rw [final]
    exact localTape.trans sameB
  · intro i cap
    rw [final,←xA]
    exact marks i cap
  · intro w
    rw [final]
    exact (localKept w).trans (kept w)
  · intro t cap
    by_cases h : t≤cut
    · have preEq : V t=phaseSpliceOldCfg 8 (Q t) := pre t h
      rw [preEq]
      exact visits t h
    · let i := t-cut
      have tick : cut+i=t := by dsimp [i]; omega
      have e := after i (by dsimp [i]; omega)
      rw [tick] at e
      rw [e]
      exact localVisits i (by change t≤cut+(4*m+2) at cap; dsimp [i]; omega)

end TwoTapes.Physical.Preparation
