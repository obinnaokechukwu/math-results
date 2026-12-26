module
public import WindowTexActualRepeatableMeasuredWidthThenOldUpperMaterial
public import WindowTexFixedActualExpandedFirstCorrectedStepMaterial
public import WindowTexFixedActualRefinedFin146ThroughCorrectedWithHeaderFieldsMaterial
public import WindowTexFixedActualSelectedSecondCopyGateWidthHeldMaterial
public import WindowTexFixedActualOriginalExpandedWidthTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Positive corrected case on the selected repeatable width host.
The actual measured width bank is paid, its producing resume mode
pays the old outgoing corrected row once, and the old upper suffix
then reaches the first original 145. All widths/long and short chart
data are derived through the actual writes on this same trace. -/
theorem texFixedActualPositiveWidthThroughFirst145WithHeaderFieldsMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r) (hp : 0<p)
    (hs : 0<UnaryShortShelfB (ConsumedPackedB b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b))
    (seed : Configuration 116 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b))
    (k s e L : Nat) (positive : 0<e) (strict : e<s) (fit : 2^e≤L)
    (ready : seed.state=114)
    (ownsA ownsB scratchA scratchB countLease stage : Int→Prop) :
    let raw := packedUnaryCount (ConsumedPackedA (UnitRulerB a))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U := texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let S := texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
    let Q := texFixedSecondFirstShortShelf hb hp hB hbody hret
    unaryCountHeader U seed.tapeB seed.headB s →
    literalShortExtent S seed.headB seed.tapeB e →
    (∀ i<e,let w:=Q (seed.tapeB (unaryCountAddress seed.headB i))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) →
    (∀ i<L,let w:=seed.tapeA (seed.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) →
    (∀ i<s,(texChildHeaderPackedWriter hbody).last
      (unitRulerOld hret (seed.tapeB (seed.headB+Int.ofNat i)))=decide (i+1=s)) →
    (∀ i<2^e,ownsA (unaryCountAddress seed.headA i) ∧ scratchA (unaryCountAddress seed.headA i)) →
    (∀ i<2^e,ownsB (unaryCountAddress seed.headB i) ∧ scratchB (unaryCountAddress seed.headB i)) →
    (∀ i<e,countLease (unaryCountAddress seed.headB i)) →
    (∀ i≤s,ownsB (seed.headB+Int.ofNat i)) →
    (∀ i<s-e,ownsA (unaryCountAddress seed.headA i) ∧ stage (unaryCountAddress seed.headA i)) →
    let T := texFixedActualOriginalExpandedWidthTableMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k
    let here := texWidthRepeatableOldView (p:=8)
      (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed seed))
    let widthTime := s+(s-e+s)
    let m := 2^e
    let ticks := if e=0 then 0 else unaryCountCompleteAt e
    let oldTime := 1+ticks+m+(m+m)+s
    let paid := widthTime+oldTime
    let R := run T here
    let out := R paid
    (∀ t<paid,(R t).state.val≠145) ∧ out.state.val=145 ∧
    out.headA=seed.headA ∧ out.headB=seed.headB+Int.ofNat s ∧
    (∀ i<L,let w:=out.tapeA (out.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) ∧
    (∀ i<m,let w:=texFixedSecondARead ha hA hr (out.tapeA (out.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) ∧
    (∀ i<s-e,let addr:=unaryCountAddress seed.headA i
      let w:=texFixedActualOriginalWidthRead hw ha hA hr (out.tapeA addr)
      stage addr ∧ rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=s-e)) ∧
    (∀ w,texHeaderFlags hbody (unitRulerOld hret (out.tapeB w))=
      texHeaderFlags hbody (unitRulerOld hret (seed.tapeB w))) := by
  intro raw U S Q header short shelf long headerChart frameA frameB countGrant headerLease widthGrant
    T here widthTime m ticks oldTime paid R out
  let q := 146+(18+4*(k+1))+2+2
  let F := texFixedActualOriginalRefinedFin146 hw hb0 ha hb hA hr hp hB hbody hret base
  let old := texFixedActualOriginalExpandedAfter146MeasuredMaterial hw hb0 ha hb hA hr hp hB hbody hret F k
  let bank := texFixedActualPreparedWidthRoundTripBankMaterial ha0 hw ha hA hr S
  let gate : Fin q := ⟨114,by dsimp[q]; omega⟩
  let launch : Fin 8 := phaseSpliceOldMode 4 (0 : Fin 4)
  let done : Fin 8 := phaseSpliceNewMode 4 (3 : Fin 4)
  let c4 := phaseSpliceView (0 : Fin 4) seed
  let bEnd := run bank (phaseSpliceView launch here) widthTime
  obtain ⟨_,earlyBank,modeBank,bankA,bankB,bankTape,ink,_,_,_,allOld⟩ :=
    texFixedActualPreparedWidthStageThroughPaidRoundTripMaterial ha0 hw ha hA hr S
      s e positive strict c4 rfl header short ownsA ownsB stage
      (fun i hi=>headerLease i hi.le) widthGrant
  have atBA : bEnd.headA=seed.headA := bankA
  have atBB : bEnd.headB=seed.headB := bankB
  have atBT : bEnd.tapeB=seed.tapeB := bankTape
  have atBD : bEnd.state=done := modeBank
  have early : ∀ t<widthTime,(run bank (phaseSpliceView launch here) t).state≠done := earlyBank
  have widthInk (i : Nat) (hi : i<s-e) :
      let addr:=unaryCountAddress seed.headA i
      let w:=texFixedActualOriginalWidthRead hw ha hA hr (bEnd.tapeA addr)
      stage addr ∧ rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=s-e) := ink i hi
  let nextSeed := phaseSpliceView (114 : Fin 116) bEnd
  have nextA : nextSeed.headA=seed.headA := atBA
  have nextB : nextSeed.headB=seed.headB := atBB
  have nextTapeB : nextSeed.tapeB=seed.tapeB := atBT
  have nextLong : ∀ i<L,let w:=nextSeed.tapeA (nextSeed.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L) := by
    intro i hi
    rw [nextA]
    have o := (allOld widthTime (Nat.le_refl _) (seed.headA+Int.ofNat i)).2
    have obs : unitRulerBits (texPreparedChildRawA hA hr (nextSeed.tapeA (seed.headA+Int.ofNat i)))=
        unitRulerBits (texPreparedChildRawA hA hr (seed.tapeA (seed.headA+Int.ofNat i))) := o
    obtain ⟨lo,hi'⟩ := long i hi
    exact ⟨(congrArg rulerLowBit obs).trans lo,(congrArg rulerHighBit obs).trans hi'⟩
  have nextShelf : ∀ i<e,let w:=Q (nextSeed.tapeB (unaryCountAddress nextSeed.headB i))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e) := by
    intro i hi; rw [nextTapeB,nextB]; exact shelf i hi
  have nextHeader : ∀ i<s,(texChildHeaderPackedWriter hbody).last
      (unitRulerOld hret (nextSeed.tapeB (nextSeed.headB+Int.ofNat i)))=decide (i+1=s) := by
    intro i hi; rw [nextTapeB,nextB]; exact headerChart i hi
  have nextFrameA (i : Nat) (hi : i<m) :
      ownsA (unaryCountAddress nextSeed.headA i) ∧ scratchA (unaryCountAddress nextSeed.headA i) := by
    rw [nextA]; exact frameA i hi
  have nextFrameB (i : Nat) (hi : i<m) :
      ownsB (unaryCountAddress nextSeed.headB i) ∧ scratchB (unaryCountAddress nextSeed.headB i) := by
    rw [nextB]; exact frameB i hi
  have nextCount (i : Nat) (hi : i<e) : countLease (unaryCountAddress nextSeed.headB i) := by
    rw [nextB]; exact countGrant i hi
  have nextLease (i : Nat) (hi : i≤s) : ownsB (nextSeed.headB+Int.ofNat i) := by
    rw [nextB]; exact headerLease i hi
  have nextReady : (run base nextSeed 0).state=(if e=0 then 115 else 114) := by
    exact (ite_eq_right (Nat.ne_of_gt positive)).symm
  have noEarlier : ∀ t<0,(run base nextSeed t).state≠114 ∧ (run base nextSeed t).state≠115 :=
    fun t ht=>(Nat.not_lt_zero t ht).elim
  let seedF := texFixedActualOriginalRefinedFin146Seed nextSeed
  let origin := texFixedActualOriginalExpandedSeedMaterial k seedF
  let y := run F seedF oldTime
  obtain ⟨first,at145,atA,atB,_,lc,sc,widthHeld,_,_,headerHeld⟩ :=
    texFixedActualRefinedFin146ThroughCorrectedWithHeaderFieldsMaterial hw hb0 ha hb hA hr hp hB hbody hret
      base nextSeed 0 e s L (by omega) fit noEarlier nextReady ownsA ownsB scratchA scratchB countLease
      nextShelf nextLong nextHeader nextFrameA nextFrameB nextCount nextLease
  have oldPrefix (t : Nat) (ht : t≤oldTime) :
      run old origin t=texFixedActualOriginalExpandedSeedMaterial k (run F seedF t) :=
    texFixedActualExpandedBeforePlacementMaterial hw hb0 ha hb hA hr hp hB hbody hret
      F seedF k oldTime first t ht
  have entered : 116≤(step old origin).state.val :=
    texFixedActualExpandedFirstCorrectedStepMaterial hw hb0 ha hb hA hr hp hB hbody hret
      base nextSeed k e nextReady
  have originEq : phaseSpliceView gate bEnd=origin := rfl
  have enteredAtBank : 116≤(step old (phaseSpliceView gate bEnd)).state.val := by
    rw [originEq]; exact entered
  have arrived : here.state=phaseSpliceOldMode 8 gate.castSucc := by
    apply Fin.ext
    change seed.state.val=114
    exact congrArg Fin.val ready
  have lowGate : gate.val<116 := by change 114<116; decide
  have went : 0<widthTime := by change 0<s+(s-e+s); omega
  obtain ⟨resume,inside,after⟩ :=
    texActualRepeatableMeasuredWidthThenOldUpperMaterial old bank gate launch done 116 lowGate
      (texFixedActualOriginalExpandedUpperRegionMaterial hw hb0 ha hb hA hr hp hB hbody hret base k)
      here arrived widthTime went atBD early enteredAtBank
  have suffix (j : Nat) :
      R (widthTime+1+j)=texWidthRepeatableOldView (p:=8) (run old origin (1+j)) := by
    rw [←originEq]
    exact after j
  have oldPos : 0<oldTime := by change 0<1+ticks+m+(m+m)+s; omega
  have clock : 1+(oldTime-1)=oldTime := by omega
  have finish : out=texWidthRepeatableOldView (p:=8) (texFixedActualOriginalExpandedSeedMaterial k y) := by
    change R paid=_
    have date : paid=widthTime+1+(oldTime-1) := by change widthTime+oldTime=widthTime+1+(oldTime-1); omega
    rw [date,suffix,clock,oldPrefix oldTime (Nat.le_refl _)]
  have widthGate := texFixedActualSelectedSecondCopyGateWidthHeldMaterial hw hb0 ha hb hA hr hp hB hbody hret
      base nextSeed 0 e noEarlier nextReady ownsA ownsB scratchA scratchB countLease
      nextShelf nextFrameA nextFrameB nextCount
  have widthY (z : Int) : texFixedActualOriginalWidthRead hw ha hA hr (y.tapeA z)=
      texFixedActualOriginalWidthRead hw ha hA hr (bEnd.tapeA z) := by
    exact (widthHeld z).trans (widthGate z)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    by_cases zero : t=0
    · subst t
      have h : (R 0).state.val=114 := congrArg Fin.val ready
      omega
    · by_cases mid : t<widthTime
      · have row := inside t (Nat.pos_of_ne_zero zero) mid
        have h : (R t).state.val=q+1+(run bank (phaseSpliceView launch here) t).state.val := congrArg (fun c=>c.state.val) row
        dsimp [q] at h
        omega
      · by_cases eq : t=widthTime
        · subst t
          have h : (R widthTime).state.val=q := congrArg (fun c=>c.state.val) resume
          dsimp [q] at h
          omega
        · have repr : widthTime+1+(t-(widthTime+1))=t := by omega
          have small : 1+(t-(widthTime+1))<oldTime := by
            change t<widthTime+oldTime at ht
            omega
          rw [←repr,suffix,oldPrefix _ small.le] at bad
          have h : (run F seedF (1+(t-(widthTime+1)))).state=145 := Fin.ext bad
          exact first _ small h
  · rw [finish]; exact congrArg Fin.val at145
  · rw [finish]; exact atA.trans nextA
  · rw [finish]; exact atB.trans (congrArg (fun x=>x+Int.ofNat s) nextB)
  · rw [finish]; exact lc
  · rw [finish]; exact sc
  · intro i hi
    obtain ⟨hstage,hlo,hhi⟩ := widthInk i hi
    rw [finish]
    have w := widthY (unaryCountAddress seed.headA i)
    exact ⟨hstage,(congrArg (fun z=>rulerLowBit (unitRulerBits z)) w).trans hlo,
      (congrArg (fun z=>rulerHighBit (unitRulerBits z)) w).trans hhi⟩

  · intro w
    rw [finish]
    change texHeaderFlags hbody (unitRulerOld hret (y.tapeB w))=_
    have held : texHeaderFlags hbody (unitRulerOld hret (y.tapeB w))=
        texHeaderFlags hbody (unitRulerOld hret (nextSeed.tapeB w)) := headerHeld w
    exact held.trans (congrArg (fun tape=>texHeaderFlags hbody (unitRulerOld hret (tape w))) nextTapeB)

end TwoTapes.Physical.Preparation
