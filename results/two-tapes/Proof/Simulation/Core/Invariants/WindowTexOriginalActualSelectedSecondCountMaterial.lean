module
public import WindowTexOriginalSecondDispatcherWordRefinementRunMaterial
public import WindowUnaryCountLiteralSchedule
public import WindowUnaryLiteralSecondRulerGateExclusion
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual second count on the selected word-refined dispatcher. The
count is measured from the actual reached corrected mode. All earlier
copy gates are excluded, including the branch not taken. -/
theorem texOriginalActualSelectedPositiveSecondCountMaterial
    {a b pa pb : Nat} {U : UnaryCountCodec a b pa pb}
    (V : UnaryCountRulerView U) (ab ba : Table 6 a b)
    (banks : unaryCountLocalBankLaw V ab ba)
    (old : Table 116 a b) (c : Configuration 116 a b) (first e : Nat)
    (positive : 0<e)
    (earlier : ∀ t<first,(run old c t).state≠114 ∧ (run old c t).state≠115)
    (ready : (run old c first).state=114)
    (header : unaryCountHeader U (run old c first).tapeB (run old c first).headB e)
    (ownsA ownsB scratchA scratchB countLease : Int → Prop)
    (frameA : ∀ i<2^e, ownsA (unaryCountAddress (run old c first).headA i) ∧ scratchA (unaryCountAddress (run old c first).headA i))
    (frameB : ∀ i<2^e, ownsB (unaryCountAddress (run old c first).headB i) ∧ scratchB (unaryCountAddress (run old c first).headB i))
    (writeHeader : ∀ i<e,countLease (unaryCountAddress (run old c first).headB i))
    (countLow : ∀ y v,V.lowB (U.putCount y v)=V.lowB y)
    (countHigh : ∀ y v,V.highB (U.putCount y v)=V.highB y) :
    let M := unaryCountTable U ab ba
    let T := texOriginalSecondDispatcherWordRefinement U.singleB old M
    let R := run T (literalSecondOldCfg c)
    let x := run old c first
    let ticks := unaryCountCompleteAt e
    let stop := first+1+ticks
    let y := R stop
    (∀ t<stop,¬literalSecondCopyGate (R t).state) ∧
    y.state=literalSecondNewMode 9 ∧ y.headA=x.headA ∧ y.headB=x.headB ∧
    (∀ t≤ticks,
      (∃ i<2^e,(R (first+1+t)).headA=unaryCountAddress x.headA i) ∧
      (∃ i<2^e,(R (first+1+t)).headB=unaryCountAddress x.headB i) ∧
      (∀ z : Int,U.keepA ((R (first+1+t)).tapeA z)=U.keepA (x.tapeA z)) ∧
      (∀ z : Int,U.keepB ((R (first+1+t)).tapeB z)=U.keepB (x.tapeB z))) ∧
    unaryCountRulerPresent V false (2^e) x.headA x.headB y.tapeA y.tapeB ∧
    ticks≤12*2^e := by
  intro M T R x ticks stop y
  let seed : Configuration 21 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  have replay : ∀ t, R (first+1+t)=literalSecondNewCfg (run M seed t) :=
    texOriginalSecondDispatcherWordRefinementPositiveRunMaterial U.singleB old M c first earlier ready
  obtain ⟨_,firstness,held,mode,atA,atB,_,_,ruler,_,budget⟩ :=
    actualUnaryCountLiteralSchedule V ab ba banks e seed positive rfl header
      ownsA ownsB scratchA scratchB countLease frameA frameB writeHeader countLow countHigh
  have final : y=literalSecondNewCfg (run M seed ticks) := replay ticks
  refine ⟨?_,?_,?_,?_,?_,?_,budget⟩
  · intro t ht gates
    unfold literalSecondCopyGate at gates
    by_cases prior : t≤first
    · have row : R t=literalSecondOldCfg (run old c t) :=
        texOriginalSecondDispatcherWordRefinementPrefix U.singleB old M c first earlier t prior
      have low : (R t).state.val<116 := by
        rw [row]
        exact (run old c t).state.isLt
      rcases gates with g | g
      · have eq : (R t).state.val=116 := congrArg Fin.val g
        omega
      · have eq : (R t).state.val=126 := congrArg Fin.val g
        omega
    · have elapsed : first+1+(t-(first+1))=t := by omega
      have small : t-(first+1)<ticks := by
        change t<first+1+ticks at ht
        omega
      rw [←elapsed,replay] at gates
      rcases gates with g | g
      · have eq : 117+(run M seed (t-(first+1))).state.val=116 := congrArg Fin.val g
        omega
      · have eq : 117+(run M seed (t-(first+1))).state.val=117+9 := congrArg Fin.val g
        exact firstness _ small (Fin.ext (Nat.add_left_cancel eq))
  · rw [final]; exact congrArg literalSecondNewMode mode
  · rw [final]; exact atA
  · rw [final]; exact atB
  · intro t cap
    rw [replay]
    exact held t cap
  · rw [final]; exact ruler

/-- The true zero branch pays the one actual singleton write. It is
not a positive counter of zero rounds and does not take the 126 gate. -/
theorem texOriginalActualSelectedZeroSecondCountMaterial
    {a b pa pb : Nat} {U : UnaryCountCodec a b pa pb}
    (V : UnaryCountRulerView U) (M : Table 21 a b)
    (old : Table 116 a b) (c : Configuration 116 a b) (first : Nat)
    (earlier : ∀t<first,(run old c t).state≠114 ∧ (run old c t).state≠115)
    (ready : (run old c first).state=115) :
    let T := texOriginalSecondDispatcherWordRefinement U.singleB old M
    let R := run T (literalSecondOldCfg c)
    let x := run old c first
    let y := R (first+1)
    (∀ t<first+1,¬literalSecondCopyGate (R t).state) ∧
    y.state=116 ∧ y.headA=x.headA ∧ y.headB=x.headB ∧
    y.tapeA=x.tapeA ∧
    (∀ z : Int,U.keepB (y.tapeB z)=U.keepB (x.tapeB z)) ∧
    unaryCountRulerPresent V false 1 x.headA x.headB y.tapeA y.tapeB := by
  intro T R x y
  have final : y=⟨116,x.tapeA,overwrite x.tapeB x.headB (U.singleB (x.tapeB x.headB)),x.headA,x.headB⟩ :=
    texOriginalSecondDispatcherWordRefinementZeroRunMaterial U.singleB old M c first earlier ready
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht gates
    have row : R t=literalSecondOldCfg (run old c t) :=
      texOriginalSecondDispatcherWordRefinementPrefix U.singleB old M c first earlier t (by omega)
    have low : (R t).state.val<116 := by
      rw [row]
      exact (run old c t).state.isLt
    unfold literalSecondCopyGate at gates
    rcases gates with g | g
    · have eq : (R t).state.val=116 := congrArg Fin.val g
      omega
    · have eq : (R t).state.val=126 := congrArg Fin.val g
      omega
  · rw [final]
  · rw [final]
  · rw [final]
  · rw [final]
  · intro z
    rw [final]
    change U.keepB (overwrite x.tapeB x.headB (U.singleB (x.tapeB x.headB)) z)=_
    by_cases eq : z=x.headB
    · subst z
      rw [overwrite,ite_eq_left rfl]
      exact U.seedKeepB _
    · rw [overwrite,ite_eq_right eq]
  · change ∀ i : Nat, i<1 →
      V.lowB (y.tapeB (unaryCountAddress x.headB i))=decide (i=0) ∧
      V.highB (y.tapeB (unaryCountAddress x.headB i))=decide (i+1=1)
    intro i hi
    have only : i=0 := by omega
    subst i
    rw [final]
    have addr : unaryCountAddress x.headB 0=x.headB := by simp [unaryCountAddress]
    rw [addr]
    change V.lowB (overwrite x.tapeB x.headB (U.singleB (x.tapeB x.headB)) x.headB)=decide (0=0) ∧
      V.highB (overwrite x.tapeB x.headB (U.singleB (x.tapeB x.headB)) x.headB)=decide (0+1=1)
    rw [overwrite,ite_eq_left rfl]
    exact V.seedB _

end TwoTapes.Physical.Preparation
