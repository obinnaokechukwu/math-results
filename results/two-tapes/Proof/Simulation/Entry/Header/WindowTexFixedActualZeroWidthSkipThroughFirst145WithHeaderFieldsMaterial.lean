module
public import WindowTexActualRepeatableMeasuredWidthThenOldUpperMaterial
public import WindowTexFixedActualExpandedFirstCorrectedStepMaterial
public import WindowTexFixedActualRefinedFin146ThroughCorrectedWithHeaderFieldsMaterial
public import WindowTexFixedActualOriginalExpandedWidthTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- True zero corrected child of a positive parent. Original 115
authors the one short count cell and reaches 116; the selected
width bank at 114 never fires. The actual same host reaches first
145 at exactly 4+s from this reached corrected seed. -/
theorem texFixedActualZeroWidthSkipThroughFirst145WithHeaderFieldsMaterial {a b r p : Nat}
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
    (k s L : Nat) (positiveS : 0<s) (fit : 1≤L) (ready : seed.state=115)
    (ownsA ownsB scratchA scratchB : Int→Prop)
    (long : ∀ i<L,let w:=seed.tapeA (seed.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L))
    (headerChart : ∀ i<s,(texChildHeaderPackedWriter hbody).last
      (unitRulerOld hret (seed.tapeB (seed.headB+Int.ofNat i)))=decide (i+1=s))
    (frameA : ∀ i<1,ownsA (unaryCountAddress seed.headA i) ∧ scratchA (unaryCountAddress seed.headA i))
    (frameB : ∀ i<1,ownsB (unaryCountAddress seed.headB i) ∧ scratchB (unaryCountAddress seed.headB i))
    (headerLease : ∀ i≤s,ownsB (seed.headB+Int.ofNat i)) :
    let T := texFixedActualOriginalExpandedWidthTableMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k
    let here := texWidthRepeatableOldView (p:=8)
      (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed seed))
    let R := run T here
    let out := R (4+s)
    (∀ t<4+s,(R t).state.val≠145) ∧ out.state.val=145 ∧
    out.headA=seed.headA ∧ out.headB=seed.headB+Int.ofNat s ∧
    (∀ i<L,let w:=out.tapeA (out.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) ∧
    (rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr (out.tapeA out.headA)))=true ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hr (out.tapeA out.headA)))=true) ∧
    (∀ w,texHeaderFlags hbody (unitRulerOld hret (out.tapeB w))=
      texHeaderFlags hbody (unitRulerOld hret (seed.tapeB w))) := by
  intro T here R out
  let q := 146+(18+4*(k+1))+2+2
  let F := texFixedActualOriginalRefinedFin146 hw hb0 ha hb hA hr hp hB hbody hret base
  let old := texFixedActualOriginalExpandedAfter146MeasuredMaterial hw hb0 ha hb hA hr hp hB hbody hret F k
  let S := texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
  let bank := texFixedActualPreparedWidthRoundTripBankMaterial ha0 hw ha hA hr S
  let gate : Fin q := ⟨114,by dsimp[q]; omega⟩
  let launch : Fin 8 := phaseSpliceOldMode 4 (0 : Fin 4)
  let done : Fin 8 := phaseSpliceNewMode 4 (3 : Fin 4)
  let seedF := texFixedActualOriginalRefinedFin146Seed seed
  let origin := texFixedActualOriginalExpandedSeedMaterial k seedF
  have noEarlier : ∀ t<0,(run base seed t).state≠114 ∧ (run base seed t).state≠115 :=
    fun t ht=>(Nat.not_lt_zero t ht).elim
  have atCorrect : (run base seed 0).state=(if (0:Nat)=0 then 115 else 114) := ready
  obtain ⟨first,at145,atA,atB,_,lc,sc,_,_,_,headerHeld⟩ :=
    texFixedActualRefinedFin146ThroughCorrectedWithHeaderFieldsMaterial hw hb0 ha hb hA hr hp hB hbody hret
      base seed 0 0 s L positiveS fit noEarlier atCorrect ownsA ownsB scratchA scratchB (fun _=>False)
      (fun i hi=>(Nat.not_lt_zero i hi).elim) long headerChart frameA frameB
      (fun _ hi=>(Nat.not_lt_zero _ hi).elim) headerLease
  let y := run F seedF (4+s)
  have early : ∀ t<4+s,(run F seedF t).state≠145 := first
  have oldPrefix (t : Nat) (ht : t≤4+s) :
      run old origin t=texFixedActualOriginalExpandedSeedMaterial k (run F seedF t) :=
    texFixedActualExpandedBeforePlacementMaterial hw hb0 ha hb hA hr hp hB hbody hret
      F seedF k (4+s) early t ht
  have entered : 116≤(step old origin).state.val :=
    texFixedActualExpandedFirstCorrectedStepMaterial hw hb0 ha hb hA hr hp hB hbody hret
      base seed k 0 atCorrect
  have skip : origin.state≠gate := by
    intro bad
    have value : seed.state.val=114 := congrArg Fin.val bad
    have real : seed.state.val=115 := congrArg Fin.val ready
    omega
  have lowGate : gate.val<116 := by change 114<116; decide
  have trace : ∀ t,R t=texWidthRepeatableOldView (p:=8) (run old origin t) :=
    texActualRepeatableSkipWidthThenOldUpperMaterial old bank gate launch done 116 lowGate
      (texFixedActualOriginalExpandedUpperRegionMaterial hw hb0 ha hb hA hr hp hB hbody hret base k)
      origin skip entered
  have finish : out=texWidthRepeatableOldView (p:=8) (texFixedActualOriginalExpandedSeedMaterial k y) := by
    change R (4+s)=_
    rw [trace,oldPrefix _ (Nat.le_refl _)]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    rw [trace,oldPrefix _ ht.le] at bad
    exact early t ht (Fin.ext bad)
  · rw [finish]; exact congrArg Fin.val at145
  · rw [finish]; exact atA
  · rw [finish]; exact atB
  · rw [finish]; exact lc
  · rw [finish]
    have bits := sc 0 (by decide)
    change rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr (y.tapeA y.headA)))=true ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hr (y.tapeA y.headA)))=true
    simp only [texFixedConcreteSecondBankLanes] at bits
    simpa [y] using bits

  · intro w
    rw [finish]
    exact headerHeld w

end TwoTapes.Physical.Preparation
