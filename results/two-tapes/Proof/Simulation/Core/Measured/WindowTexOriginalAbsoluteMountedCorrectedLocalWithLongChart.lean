module
public import WindowTexOriginalAbsoluteMountedCorrectedLocalPhysicalView
public import WindowTexOriginalFixedCarrierActualQ28LongAChart
public import WindowTexOriginalLiteralFinalNoFirePrefix
public import WindowTexOriginalLiteralShortSuffixKeepsWholeA
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texCorrectedLocalChartAppend {q a b : Nat} (T : Table q a b)
    (c : Configuration q a b) (j k : Nat) :
    run T c (j+k)=run T (run T c j) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step T) ih

/-- The genuine native local first corrected cut, augmented by the
actual A long chart. Native q25 paint is held through q28, the real
q50 has the identical A tape, and literal subsequent short rows are
all A echoes. No future long-frame assumption. -/
theorem texOriginalAbsoluteMountedCorrectedLocalWithLongChart {n a b pa pb aRaw bRaw : Nat}
    {U : UnaryCountCodec a b pa pb} (V : UnaryCountRulerView U)
    (C : UnaryFramePaintCodec a b aRaw) (D : UnaryFramePaintCodec b a bRaw)
    (F : LiteralShortCopyFields (p:=4) U)
    (aPaintMatches : C.lowB=V.lowB) (bPaintMatches : D.lowB=C.lowA)
    (countFields : ∀ x y,D.keepA x=D.keepA y →
      U.keepB x=U.keepB y ∧ U.consumed x=U.consumed y)
    (hold : ∀ (w : Fin b) (v : Bool), F.live (U.putCount w v)=F.live w ∧
      F.first (U.putCount w v)=F.first w ∧ F.last (U.putCount w v)=F.last w)
    (ab ba : Table 6 a b) (banks : unaryCountLocalBankLaw V ab ba)
    (old : Table n a b) (gate : Fin n)
    (seed : Configuration (n+116) a b) (start s : Nat) (positive : 0<s)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease : Int → Prop)
    (countLow : ∀ y v,V.lowB (U.putCount y v)=V.lowB y)
    (countHigh : ∀ y v,V.highB (U.putCount y v)=V.highB y) :
    let Bank := texOriginalFixedCarrierQ28Bank V C D ab ba
    let tail := literalShortCycleSuffix (literalScaleCycleTable F)
    let T5 := unaryBReturnShortTable Bank (literalShortCopyInstall (literalShortCopyTable F) tail)
    let Child := literalFinalQ100Table T5 (literalExtraTrimTable F)
    let T := phaseSpliceTable old Child gate (0 : Fin 116)
    let R := run T seed
    let c := R start
    let L := 2^s
    let q50 := unaryCountCompleteAt s+L+L+L+L+1+2*s
    let e := texShortExponent s
    c.state=phaseSpliceOldMode 116 gate →
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    let localSeed := phaseSpliceView (0 : Fin 116) c
    ∃ first, q50<first ∧
      first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
        extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
      (∀ t<first,(run Child localSeed t).state≠114 ∧ (run Child localSeed t).state≠115) ∧
      let z := run Child localSeed first
      z.state=(if e=0 then 115 else 114) ∧ z.headA=localSeed.headA ∧ z.headB=localSeed.headB ∧
      literalShortExtent F z.headB z.tapeB e ∧ unaryCountHeader U z.tapeB z.headB s ∧
      unaryLiveCount (unaryHalfOldLive U z.tapeB z.headB) s=0 ∧
      (∀ i<L,let w:=z.tapeA (z.headA+Int.ofNat i)
        C.lowA w=decide (i=0) ∧ C.highA w=decide (i+1=L)) := by
  intro Bank tail T5 Child T R c L q50 e atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant localSeed
  obtain ⟨first,late,clock,prior,mode,atA,atB,short,kept,quiet⟩ :=
    texOriginalAbsoluteMountedCorrectedLocalPhysicalView V C D F aPaintMatches bPaintMatches countFields hold
      ab ba banks old gate seed start s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      countLow countHigh atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
  let frame := phaseSpliceView gate c
  let shadow := phaseSpliceOldCfg 102 frame
  let see := run (phaseSpliceTable old T5 gate (0 : Fin 102)) shadow
  let c102 := phaseSpliceView (0 : Fin 102) c
  let c21 := phaseSpliceView (0 : Fin 21) c
  let x50 := run T5 c102 q50
  let cut := unaryCountCompleteAt s+L+L+L+L
  let x28 := run Bank (texOriginalFixedCarrierQ28Cfg c21) cut
  obtain ⟨_,_,q50Mode,q50A,q50B,A50,_,_,_,_,no100⟩ :=
    texOriginalFixedCarrierQ50BeforeQ100 V C D F aPaintMatches bPaintMatches countFields ab ba banks
      old gate tail shadow 0 s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      countLow countHigh rfl header frameA frameB countGrant stripeGrant shelfGrant
  obtain ⟨_,_,home28,_,chart28,_,_⟩ :=
    texOriginalFixedCarrierActualQ28LongAChart V C D aPaintMatches bPaintMatches countFields
      ab ba banks s c21 positive rfl header ownsA ownsB scratchA scratchB countLease stripeLease
      frameA frameB countGrant countLow countHigh stripeGrant
  have live : 0<q50 := by
    change 0 < (unaryCountCompleteAt s+L+L+L+L+1)+2*s
    exact Nat.add_pos_left (Nat.succ_pos _) _
  have related : see q50=phaseSpliceNewCfg n x50 := by
    obtain ⟨_,post⟩ := runPhaseSpliceAtFirst old T5 gate (0 : Fin 102) frame 0 rfl
      (fun t ht => (Nat.not_lt_zero t ht).elim)
    have localCfg : phaseSpliceView (0 : Fin 102) (run old frame 0)=c102 := rfl
    have eq := post (q50-1)
    rw [Nat.zero_add,localCfg,show q50-1+1=q50 by omega] at eq
    exact eq
  have gate50 : (see q50).state=phaseSpliceNewMode n (unaryBReturnShortNewMode (21 : Fin 73)) := by
    simpa only [Nat.zero_add] using q50Mode
  have mode50 : x50.state=50 := by
    rw [related] at gate50
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val gate50))
  have tape50 : x50.tapeA=x28.tapeA := by
    change (see (0+q50)).tapeA=x28.tapeA at A50
    rw [Nat.zero_add,related] at A50
    exact A50
  have quiet50 (t : Nat) (ht : t<q50) : (run T5 c102 t).state≠100 := no100 t (Nat.le_of_lt ht)
  have final50 : run Child localSeed q50=literalFinalPrefixCfg x50 :=
    texOriginalLiteralFinalNoFirePrefix T5 (literalExtraTrimTable F) c102 q50 quiet50 q50 (Nat.le_refl _)
  let z50 := run Child localSeed q50
  have upper50 : 29≤z50.state.val := by
    change 29≤(run Child localSeed q50).state.val
    rw [final50]
    change 29≤x50.state.val
    rw [mode50]
    decide
  have later := texOriginalLiteralShortSuffixKeepsWholeA F Bank z50 upper50 (first-q50)
  have joined : run Child localSeed first=run Child z50 (first-q50) := by
    calc
      run Child localSeed first=run Child localSeed (q50+(first-q50)) :=
        congrArg (run Child localSeed) (by omega)
      _=run Child z50 (first-q50) :=
        texCorrectedLocalChartAppend Child localSeed q50 (first-q50)
  have held : (run Child localSeed first).tapeA=x28.tapeA := by
    rw [joined,later.2.1]
    rw [show z50=literalFinalPrefixCfg x50 from final50]
    exact tape50
  refine ⟨first,late,clock,prior,mode,atA,atB,short,kept,quiet,?_⟩
  intro i hi
  rw [atA,held]
  exact chart28 i hi

end TwoTapes.Physical.Preparation
