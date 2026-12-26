module
public import WindowTexFixedConcreteSecondCopyGateTo139Consumer
public import WindowTexFixedConcreteCopyDoneTo143ResetConsumer
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual measured physical visits in the native copy rows. -/
theorem texFixedConcreteSecondCopyGateTo139PrefixVisits {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table 138 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (c : Configuration 138 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (cut m : Nat) (positive : 0<m)
    (hit : literalSecondCopyGate (run old c cut).state)
    (earlier : ∀ t<cut,¬literalSecondCopyGate (run old c t).state)
    (ownsA ownsB scratchA : Int→Prop) :
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let x := run old c cut
    (∀ i<m,let w:=P.readB (x.tapeB (x.headB+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ i<m,ownsA (x.headA+Int.ofNat i) ∧ scratchA (x.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (x.headB+Int.ofNat i)) →
    let copy := texFixedSecondLiftBank P
      (unaryShortStageOnATable a (UnitRulerB b) ha0 (consumedInnerPositive b hb0))
    let T := phaseSpliceWhenTable old copy literalSecondCopyGate (0 : Fin 2)
    let R := run T (phaseSpliceOldCfg 2 c)
    ∀ i≤m,ownsA (R (cut+i)).headA ∧ ownsB (R (cut+i)).headB := by
  intro P x chart grantA readB copy T R i hi
  let raw:=unaryShortStageOnATable a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)
  let z:=phaseSpliceView (0:Fin 2) x
  let cp:=texFixedSecondBankProject P z
  let Q:=run (texFixedSecondLiftBank P raw) z
  let S:=run raw cp
  have project (j : Nat) : texFixedSecondBankProject P (Q j)=S j :=
    texFixedSecondBankProjectRun P raw z j
  obtain ⟨visits,_,_,_⟩ :=
    unaryShortStageOnA ha0 (consumedInnerPositive b hb0) cp m positive rfl
      chart ownsA ownsB scratchA grantA readB
  have headEqA : (Q i).headA=(S i).headA :=
    congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.headA) (project i)
  have headEqB : (Q i).headB=(S i).headB :=
    congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.headB) (project i)
  let splice:=runPhaseSpliceWhenAtFirst old copy literalSecondCopyGate (0:Fin 2) c cut hit earlier
  by_cases iz : i=0
  · subst i
    change ownsA (R cut).headA ∧ ownsB (R cut).headB
    have atCut : R cut=phaseSpliceOldCfg 2 (run old c cut) := splice.1 cut (Nat.le_refl _)
    rw [atCut]
    exact ⟨(visits 0 (Nat.zero_le _)).2.2.2.1,(visits 0 (Nat.zero_le _)).2.2.2.2.1⟩
  · have h:=splice.2 (i-1)
    rw [show i-1+1=i by omega] at h
    change R (cut+i)=phaseSpliceNewCfg 138 (Q i) at h
    rw [h]
    change ownsA (Q i).headA ∧ ownsB (Q i).headB
    rw [headEqA,headEqB]
    exact ⟨(visits i hi).2.2.2.1,(visits i hi).2.2.2.2.1⟩

/-- Exact actual measured physical visits in the native two rewinds. -/
theorem texFixedConcreteCopyDoneTo143ResetPrefixVisits {a b r p : Nat}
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
    ∀ i≤m+m,ownsA (R (cut+i)).headA ∧ ownsB (R (cut+i)).headB := by
  intro P loA loB x atA atB lowA lowB grantA grantB T R i hi
  let z : Configuration 2 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b) :=
    ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  let Q:=run (unaryShortTwoRewindTable loA loB) (phaseSpliceOldCfg 2 z)
  have launchEq : phaseSpliceView (0:Fin 4) x=phaseSpliceOldCfg 2 z := rfl
  obtain ⟨first,second,_,_,_⟩ :=
    unaryShortTwoRewind loA loB z A B m positive rfl atA atB lowA lowB ownsA ownsB grantA grantB
  have splice:=runPhaseSpliceAtFirst old (unaryShortTwoRewindTable loA loB)
    (phaseSpliceNewMode 138 (1:Fin 2)) (0:Fin 4) c cut hit earlier
  by_cases iz : i=0
  · subst i
    change ownsA (R cut).headA ∧ ownsB (R cut).headB
    have atCut : R cut=phaseSpliceOldCfg 4 (run old c cut) := splice.1 cut (Nat.le_refl _)
    rw [atCut]
    exact ⟨(first 0 (Nat.zero_le _)).2.2.2.2.1,(first 0 (Nat.zero_le _)).2.2.2.2.2⟩
  · have h:=splice.2 (i-1)
    rw [show i-1+1=i by omega] at h
    change R (cut+i)=phaseSpliceNewCfg 140
      (run (unaryShortTwoRewindTable loA loB) (phaseSpliceView (0:Fin 4) x) i) at h
    rw [launchEq] at h
    rw [h]
    change ownsA (Q i).headA ∧ ownsB (Q i).headB
    by_cases early : i≤m
    · exact ⟨(first i early).2.2.2.2.1,(first i early).2.2.2.2.2⟩
    · have date : m+(i-m)=i := by omega
      have obs:=second (i-m) (by omega) (by omega)
      change (Q (m+(i-m))).headA=A ∧ _ at obs
      rw [date] at obs
      exact ⟨obs.2.2.2.2.1,obs.2.2.2.2.2⟩

end TwoTapes.Physical.Preparation
