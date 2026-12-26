module
public import WindowTexFixedActualOriginalPrepared116Material
public import WindowTexFixedActualWidthFirst145FromMeasuredCorrectedMaterial
public import WindowUnaryConsumedScheduleClock
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualStartupLengthCoversHeader (s : Nat) : s<2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ]
    have pos : 0<2^s := Nat.two_pow_pos s
    omega

/-- From the actual original entered physical parent gate, first
measure the chosen literal Fin116 q0 to corrected cut, then transport
that exact cut into the fixed expanded width table. Both positive
and zero short exponents use the same selected table. The frame
grants for width and second count follow from the actual initial
long lease, since the actual exponent is strictly smaller. -/
theorem texFixedActualOriginalQ0WidthFirst145Material {n a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r) (hp : 0<p)
    (hs : 0<UnaryShortShelfB (ConsumedPackedB b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (parent : Table n (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b))
    (gate : Fin n)
    (seed : Configuration (n+116) (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b))
    (start k s : Nat) (positive : 0<s)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease : Int→Prop) :
    let base := texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let c := run (phaseSpliceTable parent base gate (0 : Fin 116)) seed start
    let raw := packedUnaryCount (ConsumedPackedA (UnitRulerB a))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U := texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let L := 2^s
    let e := texShortExponent s
    let q50 := unaryCountCompleteAt s+L+L+L+L+1+2*s
    c.state=phaseSpliceOldMode 116 gate →
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    let localSeed := phaseSpliceView (0 : Fin 116) c
    ∃ first,q50<first ∧ first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let T := texFixedActualOriginalExpandedWidthTableMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k
    let mount := fun c=>texWidthRepeatableOldView (p:=8)
      (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed c))
    let R := run T (mount localSeed)
    let m := 2^e
    let localPaid := (if e=0 then 0 else s+(s-e+s))+
      (1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let paid := first+localPaid
    let out := R paid
    (∀ t<paid,(R t).state.val≠145) ∧ out.state.val=145 ∧
    out.headA=c.headA ∧ out.headB=c.headB+Int.ofNat s ∧
    (∀ i<L,let w:=out.tapeA (out.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) ∧
    (∀ i<m,let w:=texFixedSecondARead ha hA hr (out.tapeA (out.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) ∧
    (0<e → ∀ i<s-e,let addr:=unaryCountAddress c.headA i
      let w:=texFixedActualOriginalWidthRead hw ha hA hr (out.tapeA addr)
      scratchA addr ∧ rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=s-e)) := by
  intro base c raw U L e q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant localSeed
  obtain ⟨first,late,clock,earlier,mode,atA,atB,extent,kept,long,shelf,flags⟩ :=
    texFixedActualOriginalPrepared116CorrectedMaterial ha hA hr hb hp hB hbody hret hs hinner
      parent gate seed start s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
  have shortScalePos : 0<texShortScale s := by
    unfold texShortScale
    omega
  have strict : e<s := by
    change s-texShortScale s<s
    omega
  have fit : 2^e≤L := unaryCountPowMonotone (Nat.le_of_lt strict)
  have hsize : s<L := texActualStartupLengthCoversHeader s
  let z := run base localSeed first
  have fA : ∀ i<2^e,ownsA (unaryCountAddress z.headA i) ∧ scratchA (unaryCountAddress z.headA i) := by
    intro i hi
    rw [show z.headA=c.headA from atA]
    exact frameA i (Nat.lt_of_lt_of_le hi fit)
  have fB : ∀ i<2^e,ownsB (unaryCountAddress z.headB i) ∧ scratchB (unaryCountAddress z.headB i) := by
    intro i hi
    rw [show z.headB=c.headB from atB]
    exact frameB i (Nat.lt_of_lt_of_le hi fit)
  have cg : ∀ i<e,countLease (unaryCountAddress z.headB i) := by
    intro i hi
    rw [show z.headB=c.headB from atB]
    exact countGrant i (Nat.lt_trans hi strict)
  have hg : ∀ i≤s,ownsB (z.headB+Int.ofNat i) := by
    intro i hi
    rw [show z.headB=c.headB from atB]
    exact (frameB i (Nat.lt_of_le_of_lt hi hsize)).1
  have wg : ∀ i<s-e,ownsA (unaryCountAddress z.headA i) ∧ scratchA (unaryCountAddress z.headA i) := by
    intro i hi
    rw [show z.headA=c.headA from atA]
    have small : i<s := Nat.lt_of_lt_of_le hi (Nat.sub_le _ _)
    exact frameA i (Nat.lt_trans small hsize)
  obtain ⟨prior,reached,headA,headB,lc,sc,width⟩ :=
    texFixedActualWidthFirst145FromMeasuredCorrectedMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
      base localSeed k first s e L strict fit earlier mode ownsA ownsB scratchA scratchB countLease scratchA
      kept extent shelf long flags fA fB cg hg wg
  refine ⟨first,late,clock,prior,reached,headA.trans atA,headB.trans (congrArg (fun x=>x+Int.ofNat s) atB),lc,sc,?_⟩
  intro pos i hi
  rw [←show z.headA=c.headA from atA]
  exact width pos i hi

end TwoTapes.Physical.Preparation
