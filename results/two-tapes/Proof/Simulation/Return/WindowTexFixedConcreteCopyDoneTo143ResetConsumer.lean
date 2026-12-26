module
public import WindowTexFixedSecondBankProjection
public import WindowUnaryShortTwoRewindFirstDone
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- New consumer-compatible measured reset lemma: the two facts used by
the literal CopyThrough145 consumer, on its same fixed physical table.
No unused field of the unavailable historical theorem is asserted. -/
theorem texFixedConcreteCopyDoneTo143ResetConsumer {a b r p : Nat}
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table 140 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (c : Configuration 140 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (cut m : Nat) (A B : Int) (positive : 0<m)
    (hit : (run old c cut).state=phaseSpliceNewMode 138 (1 : Fin 2))
    (earlier : ∀ t<cut,(run old c t).state≠phaseSpliceNewMode 138 (1 : Fin 2))
    (ownsA ownsB : Int→Prop) :
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let shortLoA := fun w=>rulerLowBit (unitRulerBits (P.readA w))
    let shortLoB := fun w=>rulerLowBit (unitRulerBits (P.readB w))
    let x := run old c cut
    x.headA=A+Int.ofNat (m-1) → x.headB=B+Int.ofNat (m-1) →
    (∀ i<m,shortLoA (x.tapeA (A+Int.ofNat i))=decide (i=0)) →
    (∀ i<m,shortLoB (x.tapeB (B+Int.ofNat i))=decide (i=0)) →
    (∀ i<m,ownsA (A+Int.ofNat i)) →
    (∀ i<m,ownsB (B+Int.ofNat i)) →
    let T := phaseSpliceTable old (unaryShortTwoRewindTable shortLoA shortLoB)
      (phaseSpliceNewMode 138 (1 : Fin 2)) (0 : Fin 4)
    let R := run T (phaseSpliceOldCfg 4 c)
    (∀ t<cut+(m+m),(R t).state≠phaseSpliceNewMode 140 (3 : Fin 4)) ∧
    R (cut+(m+m))=⟨phaseSpliceNewMode 140 (3 : Fin 4),x.tapeA,x.tapeB,A,B⟩ := by
  intro P loA loB x atA atB lowA lowB grantA grantB T R
  let z : Configuration 2 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b) :=
    ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  let Q := run (unaryShortTwoRewindTable loA loB) (phaseSpliceOldCfg 2 z)
  have launchEq : phaseSpliceView (0 : Fin 4) x=phaseSpliceOldCfg 2 z := rfl
  obtain ⟨_,second,terminal,homeA,homeB⟩ :=
    unaryShortTwoRewind loA loB z A B m positive rfl atA atB lowA lowB
      ownsA ownsB grantA grantB
  obtain ⟨_,firstDone⟩ :=
    unaryShortTwoRewindFirstDone loA loB z A B m positive rfl atA atB lowA lowB
      ownsA ownsB grantA grantB
  obtain ⟨_,_,heldA,heldB,_,_⟩ := second m positive (Nat.le_refl m)
  have term : (Q (m+m)).state=(3 : Fin 4) := terminal
  have finalA : (Q (m+m)).headA=A := homeA
  have finalB : (Q (m+m)).headB=B := homeB
  have holdA : (Q (m+m)).tapeA=x.tapeA := heldA
  have holdB : (Q (m+m)).tapeB=x.tapeB := heldB
  have splice := runPhaseSpliceAtFirst old (unaryShortTwoRewindTable loA loB)
    (phaseSpliceNewMode 138 (1 : Fin 2)) (0 : Fin 4) c cut hit earlier
  have oldPrefix (t : Nat) (ht : t≤cut) :
      R t=phaseSpliceOldCfg 4 (run old c t) := splice.1 t ht
  have suffix (i : Nat) :
      R (cut+(i+1))=phaseSpliceNewCfg 140 (Q (i+1)) := by
    have h := splice.2 i
    change R (cut+(i+1))=phaseSpliceNewCfg 140
      (run (unaryShortTwoRewindTable loA loB) (phaseSpliceView (0 : Fin 4) x) (i+1)) at h
    rw [launchEq] at h
    exact h
  have paid : R (cut+(m+m))=phaseSpliceNewCfg 140 (Q (m+m)) := by
    have h := suffix (m+m-1)
    rw [show m+m-1+1=m+m by omega] at h
    exact h
  constructor
  · intro t ht bad
    by_cases le : t≤cut
    · rw [oldPrefix t le] at bad
      have vals := congrArg (fun q : Fin 144=>q.val) bad
      have bound := (run old c t).state.isLt
      change (run old c t).state.val=140+3 at vals
      omega
    · let i := t-cut-1
      have date : cut+(i+1)=t := by dsimp [i]; omega
      have before : i+1<m+m := by omega
      rw [←date,suffix i] at bad
      have vals := congrArg (fun q : Fin 144=>q.val) bad
      change 140+(Q (i+1)).state.val=140+3 at vals
      have mode : (Q (i+1)).state.val=3 := Nat.add_left_cancel vals
      have badQ : (Q (i+1)).state=(3 : Fin 4) := Fin.ext mode
      exact firstDone (i+1) before badQ
  · rw [paid]
    change (⟨phaseSpliceNewMode 140 (Q (m+m)).state,(Q (m+m)).tapeA,
      (Q (m+m)).tapeB,(Q (m+m)).headA,(Q (m+m)).headB⟩ :
      Configuration 144 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))=_
    rw [term,holdA,holdB,finalA,finalB]

end TwoTapes.Physical.Preparation
