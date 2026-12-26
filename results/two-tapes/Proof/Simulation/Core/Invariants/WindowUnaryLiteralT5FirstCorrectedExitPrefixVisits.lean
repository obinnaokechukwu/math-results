module
public import WindowUnaryLiteralT5FirstCorrectedExitFromAuthoredQ50
public import WindowUnaryLiteralScaleExistingShelfPrefixVisits
public import WindowUnaryLiteralTwoExtraTrimsPrefixVisits
import all WindowUnaryLiteralPackedShortCycleFromQ50
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual q50 through all paid scale ranks, the singleton probe,
the stationary q100 transition, both saturated trims, and the true
first corrected exit of the very same literal T5 machine. -/
theorem literalT5FirstCorrectedExitPrefixVisits {a b pa pb k : Nat}
    {U : UnaryCountCodec a b pa pb} (S : LiteralShortCopyFields (p:=k) U)
    (hold : ∀ (w : Fin b) (v : Bool), S.live (U.putCount w v)=S.live w ∧
      S.first (U.putCount w v)=S.first w ∧ S.last (U.putCount w v)=S.last w)
    (old : Table 29 a b) (c : Configuration 102 a b) (q50 s : Nat) (positive : 0<s)
    (ownsA ownsB scratchB : Int → Prop) :
    let bank:=literalScaleCycleTable S
    let T:=unaryBReturnShortTable old
      (literalShortCopyInstall (literalShortCopyTable S) (literalShortCycleSuffix bank))
    let R:=run T c
    let x:=R q50
    x.state=50 →
    unaryCountHeader U x.tapeB x.headB s →
    literalShortExtent S x.headB x.tapeB s →
    unaryLiveCount (unaryHalfOldLive U x.tapeB x.headB) s=s →
    ownsA x.headA →
    (∀ i<s,ownsB (unaryCountAddress x.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress x.headB i)) →
    let h:=unaryHalvingDepth s
    let _m:=s-h/5
    let Z:=run (literalFinalQ100Table T (literalExtraTrimTable S)) (literalFinalPrefixCfg c)
    ∀ first, (∀ t<first,(Z t).state≠114 ∧ (Z t).state≠115) →
      ∀ t, q50≤t → t≤first →
        ownsA (Z t).headA ∧ ownsB (Z t).headB := by
  intro bank T R x hit header extent initial owns read write h m Z firstExit noEarlier
  let c9 : Configuration 9 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  let clock := literalScaleClock s h+2*s
  let fin := run bank (literalScaleHalfLift 0 c9) clock
  have lifted : R (q50+clock)=unaryBReturnShortNewCfg (literalShortCycleEmbed fin) :=
    literalShortCycleFromQ50SameAlphabet old (literalShortCopyTable S) bank c q50 hit clock
  obtain ⟨mode,atA,atB,_,_,short,_,_,_⟩ :=
    literalScaleTerminalHalfOnExistingShelf S hold s c9 positive rfl header extent initial
      ownsA ownsB scratchB owns read write
  have stateFin : fin.state=50 := mode
  have state100 : (R (q50+clock)).state=100 := by
    rw [lifted]
    change unaryBReturnShortNewMode (literalShortCycleOut fin.state)=100
    rw [stateFin]
    rfl
  obtain ⟨first,bound,earlier,arrived,fixed⟩ :=
    literalSameAlphabetScaleFirstQ100 S old (literalShortCopyTable S) c (q50+clock) state100
  have real : R first=unaryBReturnShortNewCfg (literalShortCycleEmbed fin) := fixed.trans lifted
  have aheadA : (R first).headA=x.headA := by rw [real]; exact atA
  have aheadB : (R first).headB=x.headB := by rw [real]; exact atB
  have shortFirst : literalShortExtent S (R first).headB (R first).tapeB m := by
    rw [real]
    change literalShortExtent S fin.headB fin.tapeB m
    have hbFin : fin.headB=x.headB := atB
    rw [hbFin]
    exact short
  have hLeading (j : Nat) : j+1≤2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  have lo : 2^h≤s := (unaryHalvingDepthDyadic s positive).1
  have mPositive : 0<m := by
    have t := hLeading h
    have f : h/5≤h := Nat.div_le_self h 5
    dsimp only [m]
    omega
  have span : m≤s := Nat.sub_le _ _
  have trimA : ownsA (R first).headA := by rw [aheadA]; exact owns
  have trimR (i : Nat) (hi : i<m) : ownsB (unaryCountAddress (R first).headB i) := by
    rw [aheadB]
    exact read i (Nat.lt_of_lt_of_le hi span)
  have trimW (i : Nat) (hi : i<m) : scratchB (unaryCountAddress (R first).headB i) := by
    rw [aheadB]
    exact write i (Nat.lt_of_lt_of_le hi span)
  let seed : Configuration 5 a b := ⟨0,(R first).tapeA,(R first).tapeB,(R first).headA,(R first).headB⟩
  let tail:=literalExtraTrimTable S
  let finish:=first+1+extraTrimClock m
  have out : LiteralExtraTrimResult S m seed (run tail (literalExtraTrimLift 0 seed) (extraTrimClock m)) :=
    literalTwoExtraTrims S m seed mPositive rfl shortFirst ownsA ownsB scratchB trimA trimR trimW
  obtain ⟨oldTrace,newTrace⟩ := literalFinalQ100Chronology T tail c first earlier arrived
  have seedEq : (⟨0,(R first).tapeA,(R first).tapeB,(R first).headA,(R first).headB⟩ : Configuration 14 a b)=literalExtraTrimLift 0 seed := rfl
  have atFinish : Z finish=literalFinalSuffixCfg (run tail (literalExtraTrimLift 0 seed) (extraTrimClock m)) := by
    have q:=newTrace (extraTrimClock m)
    change Z finish=literalFinalSuffixCfg (run tail (⟨0,(R first).tapeA,(R first).tapeB,(R first).headA,(R first).headB⟩ : Configuration 14 a b) (extraTrimClock m)) at q
    rwa [seedEq] at q
  have seen : (Z finish).state=literalFinalSuffixMode (if m≤2 then 13 else 12) :=
    (congrArg (fun x=>x.state) atFinish).trans (congrArg literalFinalSuffixMode out.mode)
  have endMode : (Z finish).state=114 ∨ (Z finish).state=115 := by
    by_cases little : m≤2
    · right; rw [seen,ite_eq_left little]; rfl
    · left; rw [seen,ite_eq_right little]; rfl
  have cap : firstExit≤finish := by
    by_cases fit : firstExit≤finish
    · exact fit
    · obtain ⟨not114,not115⟩:=noEarlier finish (by omega)
      exact False.elim (endMode.elim not114 not115)
  intro t ht hcap
  by_cases earlierDate : t≤first
  · have remBound : t-q50≤literalScaleClock s h+2*s := by
      change first≤q50+clock at bound
      dsimp [clock] at bound
      omega
    have date : q50+(t-q50)=t := by omega
    have eqOld := oldTrace t earlierDate
    have eqScale : R t=unaryBReturnShortNewCfg
        (literalShortCycleEmbed (run bank (literalScaleHalfLift 0 c9) (t-q50))) := by
      have replay:=literalShortCycleFromQ50SameAlphabet old (literalShortCopyTable S) bank c q50 hit (t-q50)
      change R (q50+(t-q50))=_ at replay
      rwa [date] at replay
    have visit:=literalScaleExistingShelfPrefixVisits S hold s c9 positive rfl header extent initial
      ownsA ownsB scratchB owns read write h lo (t-q50) remBound
    change Z t=literalFinalPrefixCfg (R t) at eqOld
    rw [eqOld,eqScale]
    exact ⟨visit.2.1,visit.2.2⟩
  · have remBound : t-(first+1)≤extraTrimClock m := by dsimp [finish] at cap; omega
    have date : first+1+(t-(first+1))=t := by omega
    have eqTail:=newTrace (t-(first+1))
    change Z (first+1+(t-(first+1)))=literalFinalSuffixCfg (run tail (⟨0,(R first).tapeA,(R first).tapeB,(R first).headA,(R first).headB⟩ : Configuration 14 a b) (t-(first+1))) at eqTail
    rw [date,seedEq] at eqTail
    have visit:=literalTwoExtraTrimsPrefixVisits S m seed mPositive rfl shortFirst ownsA ownsB scratchB trimA trimR trimW (t-(first+1)) remBound
    rw [eqTail]
    exact ⟨visit.2.1,visit.2.2⟩

end TwoTapes.Physical.Preparation
