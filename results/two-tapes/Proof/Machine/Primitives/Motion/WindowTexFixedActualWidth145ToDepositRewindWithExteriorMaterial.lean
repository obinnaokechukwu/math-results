module
public import WindowTexFixedActualOriginalExpandedWidthTableMaterial
public import WindowTexFixedActualOriginalExpandedMeasuredAfter146WithExteriorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual reached header 145 on the selected expanded width machine.
The original placement/deposit/rewind runs on the very same physical
letters and heads in the old-upper region: no subsequent table or
future cell is independently selected. This is a relative continuation
lemma at the real cut; firstness before that cut is separate. -/
theorem texFixedActualWidth145ToDepositRewindWithExteriorMaterial {a b r p : Nat}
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
    (k L m : Nat) (mp : 0<m) (fits : m≤L)
    (z : Configuration (146+(18+4*(k+1))+2+2+1+8) (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b))
    (hit : z.state.val=145)
    (ownsA ownsB scratchB : Int→Prop) :
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let B0 := z.headB+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc := z.headB+Int.ofNat (4*L+1+(k+2)*m)
    (∀ i<L,let w:=z.tapeA (z.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) →
    (∀ i<m,let w:=texFixedSecondARead ha hA hr (z.tapeA (z.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ i<L,ownsA (z.headA+Int.ofNat i)) →
    (∀ i≤4*L+1+((k+1)*m-1),ownsB (z.headB+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    let q := 146+(18+4*(k+1))
    let T := texFixedActualOriginalExpandedWidthTableMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k
    let R := run T z
    let placement := 4*(L+L)+1+(k+1)*(m+m)
    let stop : Nat := q+2+1
    let final := R (placement+m+m)
    (∀ t<placement+m+m,(R t).state.val≠stop) ∧ final.state.val=stop ∧
    final.headA=z.headA ∧ final.headB=Bc-2 ∧ final.tapeA=z.tapeA ∧
    final.tapeB (Bc-1)=z.tapeB (Bc-1) ∧ final.tapeB Bc=z.tapeB Bc ∧
    (∀ i<m,unitRulerBits (P.readB (final.tapeB (B0+Int.ofNat i)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ i≤placement,ownsA (R i).headA ∧ ownsB (R i).headB) ∧
    (∀ i≤m,ownsA (R (placement+i)).headA ∧ ownsB (R (placement+i)).headB ∧
      (R (placement+i)).tapeB (Bc-1)=z.tapeB (Bc-1) ∧
      (R (placement+i)).tapeB Bc=z.tapeB Bc) ∧
    (∀ i≤m,ownsA (R (placement+m+i)).headA ∧ ownsB (R (placement+m+i)).headB) ∧
    (∀ w,(∀ i<m,w≠B0+Int.ofNat i) → final.tapeB w=z.tapeB w) := by
  intro P B0 Bc long short aGrant bGrant writeGrant q T R placement stop final
  let F := texFixedActualOriginalRefinedFin146 hw hb0 ha hb hA hr hp hB hbody hret base
  let old := texFixedActualOriginalExpandedAfter146MeasuredMaterial hw hb0 ha hb hA hr hp hB hbody hret F k
  let x : Configuration 146 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b) :=
    ⟨145,z.tapeA,z.tapeB,z.headA,z.headB⟩
  let origin := texFixedActualOriginalExpandedSeedMaterial k x
  have seedEq : z=texWidthRepeatableOldView (p:=8) origin := by
    exact congrArg (fun j=>({state:=j,tapeA:=z.tapeA,tapeB:=z.tapeB,headA:=z.headA,headB:=z.headB} :
      Configuration (146+(18+4*(k+1))+2+2+1+8) _ _)) (Fin.ext hit)
  have entered : 116≤origin.state.val := by change 116≤145; decide
  have same (t : Nat) : R t=texWidthRepeatableOldView (p:=8) (run old origin t) := by
    calc
      R t=run T (texWidthRepeatableOldView (p:=8) origin) t := congrArg (fun c=>run T c t) seedEq
      _=texWidthRepeatableOldView (p:=8) (run old origin t) :=
        texFixedActualOriginalExpandedPostWidthRunMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
          base k origin entered t
  obtain ⟨early,mode,atA,atB,heldA,keepReturn,keepChild,ink,placeVisits,depVisits,rewVisits,exterior⟩ :=
    texFixedActualOriginalExpandedMeasuredAfter146WithExteriorMaterial hw hb0 ha hb hA hr hp hB hbody hret
      F x 0 k L m mp fits rfl (fun t ht=>(Nat.not_lt_zero t ht).elim)
      ownsA ownsB scratchB long short aGrant bGrant writeGrant
  simp only [Nat.zero_add] at early mode atA atB heldA keepReturn keepChild ink placeVisits depVisits rewVisits exterior
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    rw [same t] at bad
    exact early t ht (Fin.ext bad)
  · rw [show final=R (placement+m+m) from rfl,same]
    exact congrArg Fin.val mode
  · rw [show final=R (placement+m+m) from rfl,same]
    exact atA
  · rw [show final=R (placement+m+m) from rfl,same]
    exact atB
  · rw [show final=R (placement+m+m) from rfl,same]
    exact heldA
  · rw [show final=R (placement+m+m) from rfl,same]
    exact keepReturn
  · rw [show final=R (placement+m+m) from rfl,same]
    exact keepChild
  · intro i hi
    rw [show final=R (placement+m+m) from rfl,same]
    exact ink i hi
  · intro i hi
    rw [same i]
    exact placeVisits i hi
  · intro i hi
    rw [same (placement+i)]
    exact depVisits i hi
  · intro i hi
    rw [same (placement+m+i)]
    exact rewVisits i hi

  · intro w clear
    rw [show final=R (placement+m+m) from rfl,same]
    exact exterior w clear

end TwoTapes.Physical.Preparation
