module
public import WindowUnaryLiteralT5RankInstallAndFirstDone
import all WindowUnaryLiteralPackedShortCycleFromQ50
public import WindowUnaryLiteralT5TerminalTrimsExistingShelf
public import WindowUnaryLiteralScaleTerminalHalfExistingShelf

public section
namespace TwoTapes.Physical.Preparation

/-- On an original T5 run, an actually reached authored q50 anchors
the verified singleton and two saturated trims. No global q50 or
recursive return is assumed. -/
theorem literalT5FromAuthoredQ50ThroughTrims {a b pa pb k : Nat}
    {U : UnaryCountCodec a b pa pb} (S : LiteralShortCopyFields (p := k) U)
    (hold : ∀ (w : Fin b) (v : Bool), S.live (U.putCount w v)=S.live w ∧
      S.first (U.putCount w v)=S.first w ∧ S.last (U.putCount w v)=S.last w)
    (old : Table 29 a b) (c : Configuration 102 a b) (q50 s : Nat) (positive : 0<s)
    (ownsA ownsB scratchB : Int → Prop) :
    let bank := literalScaleCycleTable S
    let T := unaryBReturnShortTable old
      (literalShortCopyInstall (literalShortCopyTable S) (literalShortCycleSuffix bank))
    let R := run T c
    let x := R q50
    x.state=50 →
    unaryCountHeader U x.tapeB x.headB s →
    literalShortExtent S x.headB x.tapeB s →
    unaryLiveCount (unaryHalfOldLive U x.tapeB x.headB) s=s →
    ownsA x.headA →
    (∀ i<s, ownsB (unaryCountAddress x.headB i)) →
    (∀ i<s, scratchB (unaryCountAddress x.headB i)) →
    let h := unaryHalvingDepth s
    let m := s-h/5
    ∃ q100≤q50+literalScaleClock s h+2*s,
      let Z := run (literalFinalQ100Table T (literalExtraTrimTable S)) (literalFinalPrefixCfg c)
      let y := Z (q100+1+extraTrimClock m)
      (∀ t≤q100, Z t=literalFinalPrefixCfg (R t)) ∧
      y.state=literalFinalSuffixMode (if m≤2 then 13 else 12) ∧
      y.headA=x.headA ∧ y.headB=x.headB ∧ y.tapeA=x.tapeA ∧
      literalShortExtent S x.headB y.tapeB (texShortExponent s) ∧
      unaryCountHeader U y.tapeB x.headB s ∧
      unaryLiveCount (unaryHalfOldLive U y.tapeB x.headB) s=0 ∧
      (m≤2 → S.live (y.tapeB x.headB)=false ∧
        S.first (y.tapeB x.headB)=false ∧ S.last (y.tapeB x.headB)=false) := by
  intro bank T R x hit header extent initial owns read write h m
  let c9 : Configuration 9 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  let clock := literalScaleClock s h+2*s
  let fin := run bank (literalScaleHalfLift 0 c9) clock
  have lifted : R (q50+clock)=unaryBReturnShortNewCfg (literalShortCycleEmbed fin) :=
    literalShortCycleFromQ50SameAlphabet old (literalShortCopyTable S) bank c q50 hit clock
  obtain ⟨mode,atA,atB,keepA,keepHeader,short,zero,exp,_⟩ :=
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
  have realRun : run T c first=unaryBReturnShortNewCfg (literalShortCycleEmbed fin) := real
  have aheadA : (R first).headA=x.headA := by rw [real]; exact atA
  have aheadB : (R first).headB=x.headB := by rw [real]; exact atB
  have dataA : (R first).tapeA=x.tapeA := by rw [real]; exact keepA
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
  obtain ⟨prefixTrace,outMode,outA,outB,tapeA,trimmed,fields,clearZero⟩ :=
    literalT5TerminalTrimsOnExistingShelf S T c first m mPositive earlier arrived shortFirst
      ownsA ownsB scratchB trimA trimR trimW
  refine ⟨first,by omega,prefixTrace,outMode,outA.trans aheadA,outB.trans aheadB,tapeA.trans dataA,?_,?_,?_,?_⟩
  · rw [exp]
    rwa [aheadB] at trimmed
  · intro i hi
    have saved := (fields (unaryCountAddress x.headB i)).1
    have prior := keepHeader i hi
    rw [realRun] at saved
    change U.token _=true ∧ U.first _=decide (i=0) ∧ U.last _=decide (i+1=s)
    rw [saved]
    exact prior
  · let Z := run (literalFinalQ100Table T (literalExtraTrimTable S)) (literalFinalPrefixCfg c)
    have same : unaryHalfOldLive U (Z (first+1+extraTrimClock m)).tapeB x.headB =
        unaryHalfOldLive U fin.tapeB x.headB := by
      funext i
      have f := (fields (unaryCountAddress x.headB i)).2.1
      rw [realRun] at f
      exact f
    rw [same]
    exact zero
  · intro small
    have cleared := clearZero small
    rwa [aheadB] at cleared

end TwoTapes.Physical.Preparation
