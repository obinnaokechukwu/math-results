module
public import WindowTexActualSelectedOriginalQ0ThroughArithmeticWithHeaderAndBShortChartMaterial
public import WindowTexFixedActualOriginalQ0ThroughDepositRewindWithVisits
public import WindowTexActualSelectedArithmeticBLeaseFromPlacementMaterial
public import WindowTexActualSelectedExpandedArithmeticAtFirstStopMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original physical entered q0 through actual placement, deposit,
rewind and fixed arithmetic author, all on the same concrete
expanded machine. The actual first cut is measured by the original
q0 provider and the entire old physical run retained on the new
machine. The arithmetic's additional two singleton class reads
are included in its literal absolute clock. -/
theorem texActualSelectedOriginalQ0ThroughArithmeticWithVisits {n a b r p : Nat}
    (ha0 : 0<a)
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (parent : Table n (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedArithFullB p b))
    (gate : Fin n)
    (seed : Configuration (n+116) (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedArithFullB p b))
    (start k s : Nat) (positive : 0<s)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB : Int→Prop) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let c:=run (phaseSpliceTable parent base gate (0:Fin 116)) seed start
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB a))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let Bp:=c.headB+Int.ofNat s
    let B0:=Bp+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(k+2)*m)
    let q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    c.state=phaseSpliceOldMode 116 gate →
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((k+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (Bc-2) i)) →
    let localSeed:=phaseSpliceView (0:Fin 116) c
    ∃ first,q50<first ∧ first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let N:=146+(18+4*(k+1))+2+2+1+8
    let W:=texFixedActualOriginalExpandedWidthTableMaterial ha0 hc hw ha hb hA hr hp hs hinner hB hbody hret base k
    let initial:=texWidthRepeatableOldView (p:=8)
      (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed localSeed))
    let R:=run W initial
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let headerCut:=first+localPaid
    let placement:=4*(L+L)+1+(k+1)*(m+m)
    let cut:=headerCut+(placement+m+m)
    let here:=R cut
    let T:=texActualSelectedExpandedArithmeticTable ha0 hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k
    let Q:=run T (phaseSpliceOldCfg 8 initial)
    let paid:=if e=0 then 2+s else u+u
    let final:=Q (cut+paid)
    let F:=texFixedActualArithAllocatorLens h0 hc hb hp hB hbody hret
    let bank:=texActualSelectedConcreteArithmeticBank hw ha hA hr h0 hc hb hp hB hbody hret
    let S:=run bank (phaseSpliceView (0:Fin 8) here)
    (∀ t≤cut,Q t=phaseSpliceOldCfg 8 (R t)) ∧
    (∀ t,0<t→t≤paid→Q (cut+t)=phaseSpliceNewCfg N (S t)) ∧
    (∀ t<cut+paid,(Q t).state≠phaseSpliceNewMode N (7:Fin 8)) ∧
    final.state=phaseSpliceNewMode N (7:Fin 8) ∧
    final.headA=c.headA ∧ final.headB=texSelectedArithReverseAddress (Bc-2) (u-1) ∧
    final.tapeA=here.tapeA ∧
    (∀ i<u,let w:=final.tapeB (final.headB+Int.ofNat i)
      F.digit w=false ∧ F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    (∀ t≤paid,ownsA (S t).headA ∧ ownsB (S t).headB) ∧
    (∀ t≤paid,∀ z,let w:=(S t).tapeB z; let old:=here.tapeB z
      consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret w)=
        consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret old) ∧
      unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w)=
        unitRulerBits (texFixedSecondBRead hb hp hB hbody hret old) ∧
      unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret w))=
        unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret old)) ∧
      texSelectedArithmeticOuterFieldsHeld hp hB hbody hret old w ∧ F.oldWord w=F.oldWord old) ∧
    (∀ i<m,unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (final.tapeB (B0+Int.ofNat i)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ i<L,let w:=final.tapeA (final.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) ∧
    (∀ i<m,let w:=texFixedSecondARead ha hA hr (final.tapeA (final.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) ∧
    (∀ i<s,(texChildHeaderPackedWriter hbody).first (unitRulerOld hret (final.tapeB (c.headB+Int.ofNat i)))=decide (i=0)) ∧
    (∀ t≤cut+paid,ownsA (Q t).headA ∧ ownsB (Q t).headB) := by
  intro base c raw U L e u m Bp B0 Bc q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
    corridor deposit author localSeed
  obtain ⟨first,late,clock,_,_,earlier,stop,atA,atB,_,_,_,ink,long,short,width,_,_,_,hdr,oldVisits⟩ :=
    texFixedActualOriginalQ0ThroughDepositRewindWithVisits ha0 hc hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit
  refine ⟨first,late,clock,?_⟩
  intro N W initial R localPaid headerCut placement cut here T Q paid final F bank S
  let stopMode : Fin N:=⟨146+(18+4*(k+1))+2+1,by omega⟩
  have reached : here.state=stopMode := Fin.ext stop
  have before : ∀ t<cut,(R t).state≠stopMode := by
    intro t ht eq
    exact earlier t ht (congrArg Fin.val eq)
  have aPos : here.headA=c.headA := atA
  have bPos : here.headB=Bc-2 := atB
  obtain ⟨arithOwn,_,_⟩ := texActualSelectedArithmeticBLeaseFromPlacement s k positive Bp ownsB scratchB arithB
    corridor deposit author
  have bGrant : ∀ i<u,ownsB (texSelectedArithReverseAddress here.headB i) ∧
      arithB (texSelectedArithReverseAddress here.headB i) := by
    intro i hi
    rw [bPos]
    exact arithOwn i hi
  have aGrant : ∀ i<L,ownsA (here.headA+Int.ofNat i) := by
    intro i hi
    rw [aPos]
    exact (frameA i hi).1
  obtain ⟨_,_,sum,_,_,_⟩ := texActualSelectedArithmeticScale s positive
  change u+e=s at sum
  have widthEq : s-e=u := by omega
  have widthChart : 0<e → ∀ i<u,let w:=texFixedActualOriginalWidthRead hw ha hA hr (here.tapeA (here.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=u) := by
    intro pos i hi
    have got := width pos i (by rw [widthEq]; exact hi)
    change scratchA (unaryCountAddress c.headA i) ∧
      rulerLowBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr (here.tapeA (c.headA+Int.ofNat i))))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr (here.tapeA (c.headA+Int.ofNat i))))=decide (i+1=s-e) at got
    rw [widthEq] at got
    change rulerLowBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr (here.tapeA (here.headA+Int.ofNat i))))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr (here.tapeA (here.headA+Int.ofNat i))))=decide (i+1=u)
    rw [aPos]
    exact got.2
  obtain ⟨pre,post,firstArith,finalMode,headA,headB,tapeA,chart,visits,custody⟩ :=
    texActualSelectedExpandedArithmeticAtFirstStop ha0 hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      base k initial cut s positive ownsA ownsB arithB reached before
      (fun i hi=>(long i hi).2) (fun i hi=>(short i hi).2) widthChart aGrant bGrant
  have aFinal : final.headA=here.headA := headA
  have aTape : final.tapeA=here.tapeA := tapeA
  have bFinal : final.headB=texSelectedArithReverseAddress here.headB (u-1) := headB
  refine ⟨pre,post,firstArith,finalMode,aFinal.trans aPos,bFinal.trans (congrArg (fun z=>texSelectedArithReverseAddress z (u-1)) bPos),
    aTape,chart,visits,custody,?_,?_,?_,?_,?_⟩
  · intro i hi
    have ppos : 0<paid := by
      dsimp [paid]
      split
      · omega
      · have hu : 0<u := by
          change 0<texShortScale s
          exact (texActualSelectedArithmeticScale s positive).1
        omega
    have same := congrArg (fun x=>x.tapeB (B0+Int.ofNat i)) (post paid ppos (Nat.le_refl _))
    change final.tapeB (B0+Int.ofNat i)=(S paid).tapeB (B0+Int.ofNat i) at same
    rw [same]
    exact (custody paid (Nat.le_refl _) (B0+Int.ofNat i)).2.1.trans (ink i hi)
  · intro i hi
    rw [aFinal,aTape]
    exact long i hi
  · intro i hi
    rw [aFinal,aTape]
    exact short i hi

  · intro i hi
    have ppos : 0<paid := by
      dsimp [paid]
      split
      · omega
      · have hu : 0<u := (texActualSelectedArithmeticScale s positive).1
        omega
    let addr:=c.headB+Int.ofNat i
    have same := congrArg (fun x=>x.tapeB addr) (post paid ppos (Nat.le_refl _))
    change final.tapeB addr=(S paid).tapeB addr at same
    change (texChildHeaderPackedWriter hbody).first (unitRulerOld hret (final.tapeB addr))=decide (i=0)
    rw [same]
    have fields : texSelectedArithmeticOuterFieldsHeld hp hB hbody hret (here.tapeB addr) ((S paid).tapeB addr) :=
      (custody paid (Nat.le_refl _) addr).2.2.2.1
    exact (congrArg rulerLowBit fields.2.2.2.1).trans (hdr i hi)
  · intro t ht
    by_cases early : t≤cut
    · have eq : Q t=phaseSpliceOldCfg 8 (R t) := pre t early
      rw [eq]
      exact oldVisits t early
    · have date : cut+(t-cut)=t := by omega
      have remBound : t-cut≤paid := by omega
      have eq : Q (cut+(t-cut))=phaseSpliceNewCfg N (S (t-cut)) :=
        post (t-cut) (by omega) remBound
      rw [date] at eq
      rw [eq]
      exact visits (t-cut) remBound


end TwoTapes.Physical.Preparation
