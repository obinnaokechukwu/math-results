module
public import WindowTexFixedActualOriginalQ0ThroughDepositRewindWithHeaderFirstMaterial
public import WindowTexFixedActualOriginalQ0WidthFirst145PrefixVisits
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Same genuine selected q0 through first145, placement, deposit
and rewind. This attaches all paid real visits to the existing measured
physical result, using uniqueness of the actual first145 on identical R. -/
theorem texFixedActualOriginalQ0ThroughDepositRewindWithVisits {n a b r p : Nat}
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
    (∀ i<s,(texChildHeaderPackedWriter hbody).first (unitRulerOld hret (final.tapeB (c.headB+Int.ofNat i)))=decide (i=0)) ∧
    (∀ t≤finalTime,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro base c raw U L e q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit localSeed
  obtain ⟨first,late,clock,rest⟩ :=
    texFixedActualOriginalQ0ThroughDepositRewindWithHeaderFirstMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit
  refine ⟨first,late,clock,?_⟩
  intro T mount R m localPaid paid out B0 Bc placement stop finalTime final
  obtain ⟨earlier,hit,noEarly,atStop,atA,atB,tapeA,returnHeld,childHeld,ink,long,short,width,place,dep,rew,hdr⟩ := rest
  refine ⟨earlier,hit,noEarly,atStop,atA,atB,tapeA,returnHeld,childHeld,ink,long,short,width,place,dep,rew,hdr,?_⟩
  obtain ⟨first',_,_,early',hit',visits'⟩ :=
    texFixedActualOriginalQ0WidthFirst145PrefixVisits ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
  have earlyTrue : ∀ t<first'+localPaid,(R t).state.val≠145 := early'
  have hitTrue : (R (first'+localPaid)).state.val=145 := hit'
  have earlyOld : ∀ t<paid,(R t).state.val≠145 := earlier
  have hitOld : (R paid).state.val=145 := hit
  have clockEq : first'+localPaid=paid := by
    apply Nat.le_antisymm
    · by_cases fit : first'+localPaid≤paid
      · exact fit
      · exact False.elim (earlyTrue paid (by omega) hitOld)
    · by_cases fit : paid≤first'+localPaid
      · exact fit
      · exact False.elim (earlyOld (first'+localPaid) (by omega) hitTrue)
  have prefixVisits : ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
    rw [←clockEq]
    exact visits'
  intro t ht
  by_cases early : t≤paid
  · exact prefixVisits t early
  · by_cases pp : t≤paid+placement
    · have d : paid+(t-paid)=t := by omega
      have lim : t-paid≤placement := by omega
      have h:=place (t-paid) lim
      rw [d] at h; exact h
    · by_cases dd : t≤paid+(placement+m)
      · have d : paid+(placement+(t-(paid+placement)))=t := by omega
        have lim : t-(paid+placement)≤m := by omega
        have h:=dep (t-(paid+placement)) lim
        change ownsA (R (paid+(placement+(t-(paid+placement))))).headA ∧
          ownsB (R (paid+(placement+(t-(paid+placement))))).headB ∧ _ at h
        rw [d] at h
        exact ⟨h.1,h.2.1⟩
      · have d : paid+(placement+m+(t-(paid+placement+m)))=t := by omega
        have bound : t-(paid+placement+m)≤m := by dsimp [finalTime] at ht; omega
        have h:=rew (t-(paid+placement+m)) bound
        change ownsA (R (paid+(placement+m+(t-(paid+placement+m))))).headA ∧
          ownsB (R (paid+(placement+m+(t-(paid+placement+m))))).headB at h
        rw [d] at h
        exact h

end TwoTapes.Physical.Preparation
