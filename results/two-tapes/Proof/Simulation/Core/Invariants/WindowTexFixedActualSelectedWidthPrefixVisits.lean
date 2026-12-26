module
public import WindowTexFixedActualOriginalCopyThrough145Material
public import WindowTexFixedConcreteCopyAndResetPrefixVisits
import Lean.Elab.Tactic.Omega
public import WindowTexFixedActualRefinedFin146ThroughCorrectedMaterial
public import WindowTexFixedActualSelectedSecondCopyGatePrefixVisits
public import WindowTexFixedActualPositiveWidthThroughFirst145Material
public import WindowTexFixedActualZeroWidthSkipThroughFirst145Material

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actual copy, two-rewind and header-exit visit on the fixed
Fin146 table; all three chronology splices use the observed first stop. -/
theorem texFixedActualOriginalCopyThrough145PrefixVisits {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table 138 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (c : Configuration 138 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (cut s L m : Nat) (positiveS : 0<s) (positiveM : 0<m) (_fit : m≤L)
    (hit : literalSecondCopyGate (run old c cut).state)
    (earlier : ∀ t<cut,¬literalSecondCopyGate (run old c t).state)
    (ownsA ownsB scratchA _scratchB : Int → Prop) :
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let shortLoA := fun w=>rulerLowBit (unitRulerBits (P.readA w))
    let _shortHiA := fun w=>rulerHighBit (unitRulerBits (P.readA w))
    let shortLoB := fun w=>rulerLowBit (unitRulerBits (P.readB w))
    let longLo := fun w : Fin (TexFixedSecondFullA r a)=>
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))
    let longHi := fun w : Fin (TexFixedSecondFullA r a)=>
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))
    let lastB := fun w : Fin (TexFixedSecondFullB p b)=>
      (texChildHeaderPackedWriter hbody).last (unitRulerOld hret w)
    let copy := texFixedSecondLiftBank P
      (unaryShortStageOnATable a (UnitRulerB b) ha0 (consumedInnerPositive b hb0))
    let T140 := phaseSpliceWhenTable old copy literalSecondCopyGate (0 : Fin 2)
    let T144 := phaseSpliceTable T140 (unaryShortTwoRewindTable shortLoA shortLoB)
      (phaseSpliceNewMode 138 (1 : Fin 2)) (0 : Fin 4)
    let T146 := phaseSpliceTable T144 (unaryBHeaderExitTable (a:=TexFixedSecondFullA r a) lastB)
      (phaseSpliceNewMode 140 (3 : Fin 4)) (0 : Fin 2)
    let seed140 := phaseSpliceOldCfg 2 c
    let seed144 := phaseSpliceOldCfg 4 seed140
    let seed146 := phaseSpliceOldCfg 2 seed144
    let R := run T146 seed146
    let x := run old c cut
    let copyCut := cut+m
    let resetCut := copyCut+(m+m)
    let paid := resetCut+s
    (∀ i<m,let w:=P.readB (x.tapeB (x.headB+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ i<L,let w:=x.tapeA (x.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L)) →
    (∀ i<s,lastB (x.tapeB (x.headB+Int.ofNat i))=decide (i+1=s)) →
    (∀ i<m,ownsA (x.headA+Int.ofNat i) ∧ scratchA (x.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (x.headB+Int.ofNat i)) →
    ownsA x.headA → (∀ i≤s,ownsB (x.headB+Int.ofNat i)) →
    (∀ t≤cut,R t=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (run old c t)))) ∧
    (∀ t,cut≤t → t≤paid → ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro P shortLoA shortHiA shortLoB longLo longHi lastB copy T140 T144 T146
    seed140 seed144 seed146 R x copyCut resetCut paid chart long headerChart copyGrant readB aRead headerLease
  obtain ⟨firstCopy,hitCopy,headA,headB,heldB,ink,longHeld,widthHeld⟩ :=
    texFixedConcreteSecondCopyGateTo139Consumer ha0 hb0 ha hb hA hr hp hB hbody hret
      old c cut m positiveM hit earlier ownsA ownsB scratchA chart copyGrant readB
  let y := run T140 seed140 copyCut
  have stopA (i : Nat) (hi : i<m) : shortLoA (y.tapeA (x.headA+Int.ofNat i))=decide (i=0) :=
    (congrArg rulerLowBit (ink i hi)).trans (rulerTwoBitsRead (decide (i=0)) (decide (i+1=m))).1
  have stopB (i : Nat) (hi : i<m) : shortLoB (y.tapeB (x.headB+Int.ofNat i))=decide (i=0) := by
    rw [heldB]
    exact (chart i hi).1
  obtain ⟨firstReset,atReset⟩ :=
    texFixedConcreteCopyDoneTo143ResetConsumer ha hb hA hr hp hB hbody hret T140 seed140
      copyCut m x.headA x.headB positiveM hitCopy firstCopy ownsA ownsB
      headA headB stopA stopB (fun i hi=>(copyGrant i hi).1) readB
  let z := run T144 seed144 resetCut
  have pose : z=⟨phaseSpliceNewMode 140 (3 : Fin 4),y.tapeA,x.tapeB,x.headA,x.headB⟩ := by
    change z=⟨phaseSpliceNewMode 140 (3 : Fin 4),y.tapeA,y.tapeB,x.headA,x.headB⟩ at atReset
    rw [heldB] at atReset
    exact atReset
  have hitReset : z.state=phaseSpliceNewMode 140 (3 : Fin 4) := by rw [pose]
  have oldHeader (i : Nat) (hi : i<s) : lastB (z.tapeB (z.headB+Int.ofNat i))=decide (i+1=s) := by
    rw [pose]
    exact headerChart i hi
  have poseRun : run T144 seed144 resetCut=⟨phaseSpliceNewMode 140 (3:Fin 4),y.tapeA,x.tapeB,x.headA,x.headB⟩ := pose
  obtain ⟨beforeHeader,_,_,_,_,_,_,headerVisits⟩ :=
    texModernOriginalHeaderExitGraftPaid T144 seed144 resetCut (phaseSpliceNewMode 140 (3:Fin 4))
      s positiveS lastB hitReset firstReset oldHeader ownsA ownsB
      (by rw [poseRun]; exact aRead) (fun i hi=>by rw [poseRun]; exact headerLease i hi)
  have beforeReset := (runPhaseSpliceAtFirst T140 (unaryShortTwoRewindTable shortLoA shortLoB)
    (phaseSpliceNewMode 138 (1:Fin 2)) (0:Fin 4) seed140 copyCut hitCopy firstCopy).1
  have copyVisits := texFixedConcreteSecondCopyGateTo139PrefixVisits ha0 hb0 ha hb hA hr hp hB hbody hret
    old c cut m positiveM hit earlier ownsA ownsB scratchA chart copyGrant readB
  have resetVisits := texFixedConcreteCopyDoneTo143ResetPrefixVisits ha hb hA hr hp hB hbody hret
    T140 seed140 copyCut m x.headA x.headB positiveM hitCopy firstCopy ownsA ownsB
    headA headB stopA stopB (fun i hi=>(copyGrant i hi).1) readB
  have beforeCopy := (runPhaseSpliceWhenAtFirst old copy literalSecondCopyGate (0:Fin 2) c cut hit earlier).1
  refine ⟨?_,?_⟩
  · intro t ht
    have inCopy : t≤copyCut := by dsimp [copyCut]; omega
    have inReset : t≤resetCut := by dsimp [resetCut]; omega
    have eqH : R t=phaseSpliceOldCfg 2 (run T144 seed144 t) := beforeHeader t inReset
    have eqR : run T144 seed144 t=phaseSpliceOldCfg 4 (run T140 seed140 t) := beforeReset t inCopy
    have eqC : run T140 seed140 t=phaseSpliceOldCfg 2 (run old c t) := beforeCopy t ht
    rw [eqH,eqR,eqC]
  · intro t ht hpaid
    by_cases early : t≤copyCut
    · have within : t≤resetCut := by dsimp [resetCut]; omega
      have eqH : R t=phaseSpliceOldCfg 2 (run T144 seed144 t) := beforeHeader t within
      have eqR : run T144 seed144 t=phaseSpliceOldCfg 4 (run T140 seed140 t) := beforeReset t early
      rw [eqH,eqR]
      have h:=copyVisits (t-cut) (by dsimp [copyCut] at early; omega)
      have date : cut+(t-cut)=t := by omega
      rw [date] at h
      exact h
    · by_cases mid : t≤resetCut
      · have eqH : R t=phaseSpliceOldCfg 2 (run T144 seed144 t) := beforeHeader t mid
        rw [eqH]
        have h:=resetVisits (t-copyCut) (by dsimp [resetCut] at mid; omega)
        have date : copyCut+(t-copyCut)=t := by omega
        rw [date] at h
        exact h
      · have h:=headerVisits (t-resetCut) (by dsimp [paid] at hpaid; omega)
        have date : resetCut+(t-resetCut)=t := by omega
        rw [date] at h
        exact h

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected Fin146 from corrected cut through the real second
count, copy, reset and header exit. The early segment is exactly the
old-prefix projection, not a guessed relation of unrelated endpoints. -/
theorem texFixedActualRefinedFin146CorrectedPrefixVisits {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (seed : Configuration 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (first e s L : Nat) (spos : 0<s) (fit : 2^e≤L)
    (earlier : ∀ t<first,(run base seed t).state≠114 ∧ (run base seed t).state≠115)
    (ready : (run base seed first).state=(if e=0 then 115 else 114))
    (ownsA ownsB scratchA scratchB countLease : Int→Prop) :
    let z := run base seed first
    let S := texFixedSecondFirstShortShelf hb hp hB hbody hret
    let _P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    (∀ i<e,let w:=S (z.tapeB (unaryCountAddress z.headB i))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧
      unaryShortShelfLast w=decide (i+1=e)) →
    (∀ i<L,let w:=z.tapeA (z.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) →
    (∀ i<s,(texChildHeaderPackedWriter hbody).last (unitRulerOld hret (z.tapeB (z.headB+Int.ofNat i)))=decide (i+1=s)) →
    (∀ i<2^e,ownsA (unaryCountAddress z.headA i) ∧ scratchA (unaryCountAddress z.headA i)) →
    (∀ i<2^e,ownsB (unaryCountAddress z.headB i) ∧ scratchB (unaryCountAddress z.headB i)) →
    (∀ i<e,countLease (unaryCountAddress z.headB i)) →
    (∀ i≤s,ownsB (z.headB+Int.ofNat i)) →
    let D := texFixedActualOriginalSecondDispatcher ha0 hb0 ha hb hA hr hp hB hbody hret base
    let ticks := if e=0 then 0 else unaryCountCompleteAt e
    let cut := first+1+ticks
    let _x := run D (literalSecondOldCfg seed) cut
    let m := 2^e
    let paid := cut+m+(m+m)+s
    let T := texFixedActualOriginalRefinedFin146 ha0 hb0 ha hb hA hr hp hB hbody hret base
    let R := run T (texFixedActualOriginalRefinedFin146Seed seed)
    (∀ t≤cut,R t=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (run D (literalSecondOldCfg seed) t)))) ∧
    (∀ t,first≤t → t≤paid → ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro z S P shelf long header frameA frameB countGrant headerLease D ticks cut x m paid T R
  obtain ⟨before,gate,atA,atB,ruler,longHeld,headerHeld,budget⟩ :=
    texFixedActualSelectedSecondCopyGateFromCorrectedMaterial ha0 hb0 ha hb hA hr hp hB hbody hret
      base seed first e earlier ready ownsA ownsB scratchA scratchB countLease shelf frameA frameB countGrant
  have xA : x.headA=z.headA := atA
  have xB : x.headB=z.headB := atB
  have chart (i : Nat) (hi : i<m) :
      let w:=P.readB (x.tapeB (x.headB+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m) := by
    rw [xB]
    exact ruler i hi
  have longChart (i : Nat) (hi : i<L) :
      let w:=x.tapeA (x.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L) := by
    rw [xA]
    change rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr (x.tapeA (z.headA+Int.ofNat i))))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr (x.tapeA (z.headA+Int.ofNat i))))=decide (i+1=L)
    rw [longHeld]
    exact long i hi
  have headerChart (i : Nat) (hi : i<s) :
      (texChildHeaderPackedWriter hbody).last (unitRulerOld hret (x.tapeB (x.headB+Int.ofNat i)))=decide (i+1=s) := by
    rw [xB]
    change rulerHighBit (texHeaderFlags hbody (unitRulerOld hret
      (x.tapeB (z.headB+Int.ofNat i))))=decide (i+1=s)
    rw [headerHeld]
    exact header i hi
  have ca (i : Nat) (hi : i<m) : ownsA (x.headA+Int.ofNat i) ∧ scratchA (x.headA+Int.ofNat i) := by
    rw [xA]; exact frameA i hi
  have cb (i : Nat) (hi : i<m) : ownsB (x.headB+Int.ofNat i) := by
    rw [xB]; exact (frameB i hi).1
  have hm : 0<m := Nat.pow_pos (by decide)
  have home : ownsA x.headA := by
    have h := (ca 0 hm).1
    simpa using h
  have lease (i : Nat) (hi : i≤s) : ownsB (x.headB+Int.ofNat i) := by
    rw [xB]; exact headerLease i hi
  obtain ⟨pre,post⟩ :=
    texFixedActualOriginalCopyThrough145PrefixVisits ha0 hb0 ha hb hA hr hp hB hbody hret
      D (literalSecondOldCfg seed) cut s L m spos hm fit gate before
      ownsA ownsB scratchA scratchB chart longChart headerChart ca cb home lease
  have initialVisits :=
    texFixedActualSelectedSecondCopyGatePrefixVisits ha0 hb0 ha hb hA hr hp hB hbody hret
      base seed first e earlier ready ownsA ownsB scratchA scratchB countLease shelf frameA frameB countGrant
  refine ⟨pre,?_⟩
  intro t ht hpaid
  by_cases early : t≤cut
  · have eq : R t=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (run D (literalSecondOldCfg seed) t))) := pre t early
    rw [eq]
    exact initialVisits t ht early
  · exact post t (by omega) hpaid

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real selected positive width bank, followed by the actual
Fin146 suffix. All intermediate visits come from native width-bank
ownership and true old-prefix projection, including the resume row. -/
theorem texFixedActualPositiveWidthPrefixVisits {a b r p : Nat}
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
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro raw U S Q header short shelf long headerChart frameA frameB countGrant headerLease widthGrant
    T here widthTime m ticks oldTime paid R
  let q := 146+(18+4*(k+1))+2+2
  let F := texFixedActualOriginalRefinedFin146 hw hb0 ha hb hA hr hp hB hbody hret base
  let old := texFixedActualOriginalExpandedAfter146MeasuredMaterial hw hb0 ha hb hA hr hp hB hbody hret F k
  let bank := texFixedActualPreparedWidthRoundTripBankMaterial ha0 hw ha hA hr S
  let gate : Fin q := ⟨114,by dsimp[q]; omega⟩
  let launch : Fin 8 := phaseSpliceOldMode 4 (0 : Fin 4)
  let done : Fin 8 := phaseSpliceNewMode 4 (3 : Fin 4)
  let c4 := phaseSpliceView (0 : Fin 4) seed
  let bEnd := run bank (phaseSpliceView launch here) widthTime
  obtain ⟨_,earlyBank,modeBank,bankA,bankB,bankTape,ink,_,_,bankVisits,allOld⟩ :=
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
  obtain ⟨first,at145,atA,atB,_,lc,sc,widthHeld,_,_⟩ :=
    texFixedActualRefinedFin146ThroughCorrectedMaterial hw hb0 ha hb hA hr hp hB hbody hret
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
  have lateVisits :=
    (texFixedActualRefinedFin146CorrectedPrefixVisits hw hb0 ha hb hA hr hp hB hbody hret
      base nextSeed 0 e s L (by omega) fit noEarlier nextReady ownsA ownsB scratchA scratchB countLease
      nextShelf nextLong nextHeader nextFrameA nextFrameB nextCount nextLease).2
  intro t ht
  by_cases tz : t=0
  · subst t
    have aa : ownsA seed.headA := by simpa [unaryCountAddress] using (frameA 0 (Nat.two_pow_pos e)).1
    have bb : ownsB seed.headB := by simpa [unaryCountAddress] using (frameB 0 (Nat.two_pow_pos e)).1
    exact ⟨aa,bb⟩
  · by_cases early : t<widthTime
    · have eq : R t=phaseSpliceNewCfg (q+1) (run bank (phaseSpliceView launch here) t) :=
        inside t (Nat.pos_of_ne_zero tz) early
      rw [eq]
      exact ⟨(bankVisits t early.le).1,(bankVisits t early.le).2.1⟩
    · by_cases equal : t=widthTime
      · subst t
        have eq : R widthTime=⟨phaseSpliceOldMode 8 (Fin.last q),bEnd.tapeA,bEnd.tapeB,bEnd.headA,bEnd.headB⟩ := resume
        rw [eq]
        exact ⟨(bankVisits widthTime (Nat.le_refl _)).1,(bankVisits widthTime (Nat.le_refl _)).2.1⟩
      · have date : widthTime+1+(t-(widthTime+1))=t := by omega
        have remBound : 1+(t-(widthTime+1))≤oldTime := by change t≤widthTime+oldTime at ht; omega
        have eq := suffix (t-(widthTime+1))
        rw [date,oldPrefix _ remBound] at eq
        rw [eq]
        exact lateVisits _ (Nat.zero_le _) remBound

/-- The true zero branch skips the positive width bank, then pays the
actual singleton, copy, two rewinds and header exit. -/
theorem texFixedActualZeroWidthSkipPrefixVisits {a b r p : Nat}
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
    ∀ t≤4+s,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro T here R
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
  obtain ⟨first,at145,atA,atB,_,lc,sc,_,_,_⟩ :=
    texFixedActualRefinedFin146ThroughCorrectedMaterial hw hb0 ha hb hA hr hp hB hbody hret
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
  have visit :=
    (texFixedActualRefinedFin146CorrectedPrefixVisits hw hb0 ha hb hA hr hp hB hbody hret
      base seed 0 0 s L positiveS fit noEarlier atCorrect ownsA ownsB scratchA scratchB (fun _=>False)
      (fun i hi=>(Nat.not_lt_zero i hi).elim) long headerChart frameA frameB
      (fun _ hi=>(Nat.not_lt_zero _ hi).elim) headerLease).2
  intro t ht
  rw [trace,oldPrefix _ ht]
  exact visit t (Nat.zero_le _) ht

end TwoTapes.Physical.Preparation
