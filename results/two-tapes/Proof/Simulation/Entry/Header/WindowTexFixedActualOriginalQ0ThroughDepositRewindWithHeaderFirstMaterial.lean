module
public import WindowTexFixedActualOriginalQ0WidthFirst145WithHeaderFirstMaterial
public import WindowTexFixedActualWidth145ToDepositRewindWithExteriorMaterial
public import WindowTexFixedActualWidthBefore145ExcludesPlacementMaterial
public import WindowUnaryConsumedScheduleClock
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualQ0PlacementAppend {n a b : Nat} (T : Table n a b)
    (c : Configuration n a b) (j t : Nat) :
    run T c (j+t)=run T (run T c j) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (step T) ih

/-- Absolute measured original q0 through first placement/deposit and
A-only rewind, on the same actual selected fixed width table. The
inner header cut is the measured one produced by the original startup.
Actual physical B corridor and destination ownership remain explicit,
as required by the original frame lease. -/
theorem texFixedActualOriginalQ0ThroughDepositRewindWithHeaderFirstMaterial {n a b r p : Nat}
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
    (∀ i≤4*L+1+((k+1)*2^e-1),ownsB (c.headB+Int.ofNat s+Int.ofNat i)) →
    (∀ i<2^e,let z:=c.headB+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*2^e-1))+Int.ofNat i
      ownsB z ∧ scratchB z) →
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
    let B0 := c.headB+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc := c.headB+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)
    let placement := 4*(L+L)+1+(k+1)*(m+m)
    let stop := 146+(18+4*(k+1))+2+1
    let finalTime := paid+(placement+m+m)
    let final := R finalTime
    (∀ t<paid,(R t).state.val≠145) ∧ out.state.val=145 ∧
    (∀ t<finalTime,(R t).state.val≠stop) ∧ final.state.val=stop ∧
    final.headA=c.headA ∧ final.headB=Bc-2 ∧ final.tapeA=out.tapeA ∧
    final.tapeB (Bc-1)=out.tapeB (Bc-1) ∧ final.tapeB Bc=out.tapeB Bc ∧
    (∀ i<m,unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (final.tapeB (B0+Int.ofNat i)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ i<L,let w:=final.tapeA (final.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) ∧
    (∀ i<m,let w:=texFixedSecondARead ha hA hr (final.tapeA (final.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) ∧
    (0<e → ∀ i<s-e,let addr:=unaryCountAddress c.headA i
      let w:=texFixedActualOriginalWidthRead hw ha hA hr (final.tapeA addr)
      scratchA addr ∧ rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=s-e)) ∧
    (∀ i≤placement,ownsA (R (paid+i)).headA ∧ ownsB (R (paid+i)).headB) ∧
    (∀ i≤m,ownsA (R (paid+(placement+i))).headA ∧ ownsB (R (paid+(placement+i))).headB ∧
      (R (paid+(placement+i))).tapeB (Bc-1)=out.tapeB (Bc-1) ∧
      (R (paid+(placement+i))).tapeB Bc=out.tapeB Bc) ∧
    (∀ i≤m,ownsA (R (paid+(placement+m+i))).headA ∧ ownsB (R (paid+(placement+m+i))).headB) ∧
    (∀ i<s,(texChildHeaderPackedWriter hbody).first (unitRulerOld hret (final.tapeB (c.headB+Int.ofNat i)))=decide (i=0)) := by
  intro base c raw U L e q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit localSeed
  obtain ⟨first,late,clock,earlier,hit,atA,atB,long,short,width,hdr⟩ :=
    texFixedActualOriginalQ0WidthFirst145WithHeaderFirstMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
  refine ⟨first,late,clock,?_⟩
  intro T mount R m localPaid paid out B0 Bc placement stop finalTime final
  let initial := mount localSeed
  have pos : 0<m := Nat.two_pow_pos e
  have fit : m≤L := unaryCountPowMonotone (show e≤s from Nat.sub_le _ _)
  have aHome : out.headA=c.headA := atA
  have bHome : out.headB=c.headB+Int.ofNat s := atB
  have aGrant : ∀ i<L,ownsA (out.headA+Int.ofNat i) := by
    intro i hi
    rw [aHome]
    exact (frameA i hi).1
  have bGrant : ∀ i≤4*L+1+((k+1)*m-1),ownsB (out.headB+Int.ofNat i) := by
    intro i hi
    rw [bHome]
    exact corridor i hi
  have writeGrant : ∀ i<m,ownsB (out.headB+Int.ofNat (4*L+1+((k+1)*m-1))+Int.ofNat i) ∧
      scratchB (out.headB+Int.ofNat (4*L+1+((k+1)*m-1))+Int.ofNat i) := by
    intro i hi
    rw [bHome]
    exact deposit i hi
  have first145 : ∀ t<paid,(R t).state.val≠145 := earlier
  have at145 : out.state.val=145 := hit
  obtain ⟨early,mode,headA,headB,heldA,returnHeld,childHeld,ink,placeVisits,depVisits,rewVisits,exterior⟩ :=
    texFixedActualWidth145ToDepositRewindWithExteriorMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
      base k L m pos fit out at145 ownsA ownsB scratchB long short aGrant bGrant writeGrant
  have tail (i : Nat) : R (paid+i)=run T out i :=
    texActualQ0PlacementAppend T initial paid i
  have finish : final=run T out (placement+m+m) := tail _
  have seedLow : initial.state.val<146 := by
    change localSeed.state.val<146
    have h := localSeed.state.isLt
    omega
  have barrier (t : Nat) (ht : t≤paid) : (R t).state.val<146 ∨
      146+(18+4*(k+1))+2+2≤(R t).state.val :=
    texFixedActualWidthBefore145ExcludesPlacementMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
      base k initial seedLow paid first145 t ht
  have noEarly : ∀ t<finalTime,(R t).state.val≠stop := by
    intro t ht bad
    by_cases h : t≤paid
    · rcases barrier t h with h'|h'
      · dsimp [stop] at bad
        omega
      · dsimp [stop] at bad
        omega
    · have date : paid+(t-paid)=t := by omega
      have limit : t-paid<placement+m+m := by
        change t<paid+(placement+m+m) at ht
        omega
      have eqR : R t=run T out (t-paid) := (congrArg R date.symm).trans (tail (t-paid))
      exact early (t-paid) limit ((congrArg (fun x=>x.state.val) eqR).symm.trans bad)
  have b0Eq : out.headB+Int.ofNat (4*L+1+((k+1)*m-1))=B0 := by rw [bHome]
  have bcEq : out.headB+Int.ofNat (4*L+1+(k+2)*m)=Bc := by rw [bHome]
  have finalA : final.headA=out.headA := (congrArg (fun x=>x.headA) finish).trans headA
  have finalTape : final.tapeA=out.tapeA := (congrArg (fun x=>x.tapeA) finish).trans heldA
  refine ⟨first145,at145,noEarly,?_,finalA.trans aHome,?_,finalTape,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (congrArg (fun x=>x.state.val) finish).trans mode
  · rw [finish,←bcEq]
    exact headB
  · rw [finish,←bcEq]
    exact returnHeld
  · rw [finish,←bcEq]
    exact childHeld
  · intro i hi
    rw [finish,←b0Eq]
    exact ink i hi
  · intro i hi
    rw [finalA,finalTape]
    exact long i hi
  · intro i hi
    rw [finalA,finalTape]
    exact short i hi
  · intro h i hi
    rw [finalTape]
    exact width h i hi
  · intro i hi
    rw [tail i]
    exact placeVisits i hi
  · intro i hi
    rw [tail (placement+i),←bcEq]
    exact depVisits i hi
  · intro i hi
    rw [tail (placement+m+i)]
    exact rewVisits i hi

  · intro i hi
    have clear : ∀ j<m,c.headB+Int.ofNat i≠out.headB+Int.ofNat (4*L+1+((k+1)*m-1))+Int.ofNat j := by
      intro j _
      rw [bHome]
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [finish,exterior _ clear]
    exact hdr i hi

end TwoTapes.Physical.Preparation
