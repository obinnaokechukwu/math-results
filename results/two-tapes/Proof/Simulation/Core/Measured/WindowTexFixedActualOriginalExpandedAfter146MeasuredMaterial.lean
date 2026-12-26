module
public import WindowTexFixedActualExpandedPlacementReachedLowMaterial
public import WindowTexFixedConcreteFirstPlacementToFixedShortHighConsumer
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Revised original common startup on the unchanged selected carrier.
The old literal Fin146 prefix (including its original positive/zero
dispatcher) is followed by the fixed short-count placement, actual
lower-lane deposit and A-only rewind. -/
def texFixedActualOriginalExpandedAfter146MeasuredMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table 146 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b)) (n : Nat) :
    Table (146+(18+4*(n+1))+2+2) (TexFixedSecondFullA r a) (TexFixedSecondFullB p b) :=
  let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let shortLoA := fun w=>rulerLowBit (unitRulerBits (P.readA w))
  let T := texFixedActualExpandedPlacementTableMaterial ha hA hr n old
  let stop := phaseSpliceNewMode 146 (⟨18+4*(n+1)-1,by omega⟩ : Fin (18+4*(n+1)))
  let dep := texFixedSecondLiftBank P
    (rulerSingleCopyTable (packedRulerDouble a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)))
  let J := phaseSpliceTable T dep stop (0:Fin 2)
  phaseSpliceTable J (signedRulerDriveTable (b:=TexFixedSecondFullB p b) shortLoA .left .stay false)
    (phaseSpliceNewMode (146+(18+4*(n+1))) (1:Fin 2)) (0:Fin 2)

def texFixedActualOriginalExpandedSeedMaterial {a b : Nat} (n : Nat) (c : Configuration 146 a b) :
    Configuration (146+(18+4*(n+1))+2+2) a b :=
  phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg (18+4*(n+1)) c))

/-- Genuine arbitrary first reached original q145 header cut. Only
layout-derived ownership is still supplied; no later state, tape image,
clock, or short-high marker is a premise. This theorem binds both
positive and zero first-header measurements without changing their
original dispatcher. -/
theorem texFixedActualOriginalExpandedMeasuredAfter146Material {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table 146 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (c : Configuration 146 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (cut n L m : Nat) (mp : 0<m) (fits : m≤L)
    (hit : (run old c cut).state=phaseSpliceNewMode 144 (1 : Fin 2))
    (first : ∀ t<cut,(run old c t).state≠phaseSpliceNewMode 144 (1 : Fin 2))
    (ownsA ownsB scratchB : Int→Prop) :
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let shortLoA := fun w=>rulerLowBit (unitRulerBits (P.readA w))
    let shortHiA := fun w=>rulerHighBit (unitRulerBits (P.readA w))
    let longLo := fun w : Fin (TexFixedSecondFullA r a)=>
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))
    let longHi := fun w : Fin (TexFixedSecondFullA r a)=>
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))
    let x := run old c cut
    let B0 := x.headB+Int.ofNat (4*L+1+((n+1)*m-1))
    let Bc := x.headB+Int.ofNat (4*L+1+(n+2)*m)
    (∀ i<L,let w:=x.tapeA (x.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L)) →
    (∀ i<m,let w:=x.tapeA (x.headA+Int.ofNat i)
      shortLoA w=decide (i=0) ∧ shortHiA w=decide (i+1=m)) →
    (∀ i<L,ownsA (x.headA+Int.ofNat i)) →
    (∀ i≤4*L+1+((n+1)*m-1),ownsB (x.headB+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    let q := 146+(18+4*(n+1))
    let T := texFixedActualOriginalExpandedAfter146MeasuredMaterial ha0 hb0 ha hb hA hr hp hB hbody hret old n
    let R := run T (texFixedActualOriginalExpandedSeedMaterial n c)
    let placement := 4*(L+L)+1+(n+1)*(m+m)
    let placed := cut+placement
    let stop := phaseSpliceNewMode (q+2) (1:Fin 2)
    let final := R (placed+m+m)
    (∀ t<placed+m+m,(R t).state≠stop) ∧ final.state=stop ∧
    final.headA=x.headA ∧ final.headB=Bc-2 ∧ final.tapeA=x.tapeA ∧
    final.tapeB (Bc-1)=x.tapeB (Bc-1) ∧ final.tapeB Bc=x.tapeB Bc ∧
    (∀ i<m,unitRulerBits (P.readB (final.tapeB (B0+Int.ofNat i)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ i≤placement,ownsA (R (cut+i)).headA ∧ ownsB (R (cut+i)).headB) ∧
    (∀ i≤m,ownsA (R (placed+i)).headA ∧ ownsB (R (placed+i)).headB ∧
      (R (placed+i)).tapeB (Bc-1)=x.tapeB (Bc-1) ∧
      (R (placed+i)).tapeB Bc=x.tapeB Bc) ∧
    (∀ i≤m,ownsA (R (placed+m+i)).headA ∧ ownsB (R (placed+m+i)).headB) := by
  intro P shortLoA shortHiA longLo longHi x B0 Bc long short aGrant bGrant writeGrant
    q T R placement placed stop final
  let psize := 18+4*(n+1)
  let Q := texFixedActualExpandedPlacementTableMaterial ha hA hr n old
  let placedStop := phaseSpliceNewMode 146 (⟨psize-1,by dsimp [psize]; omega⟩ : Fin psize)
  let seed := phaseSpliceOldCfg psize c
  let y := run Q seed placed
  obtain ⟨_,earlyPlaced,land,visits,headRelation,source,ownSource,_,_⟩ :=
    texFixedActualExpandedPlacementReachedLowMaterial ha hA hr old c cut n L m mp fits hit first
      ownsA ownsB long short aGrant bGrant
  have atPlaced : y=⟨placedStop,x.tapeA,x.tapeB,x.headA,B0⟩ := land
  have hitPlaced : y.state=placedStop := congrArg (fun z : Configuration q _ _=>z.state) atPlaced
  have ownDest (i : Nat) (hi : i<m) : ownsB (y.headB+Int.ofNat i) ∧ scratchB (y.headB+Int.ofNat i) := by
    rw [atPlaced]
    exact writeGrant i hi
  obtain ⟨heldMid,earlyFinal,landFinal,keepReturn,keepChild,ink,depVisits,rewVisits⟩ :=
    texFixedConcreteFirstPlacementToFixedShortHighConsumer ha0 hb0 ha hb hA hr hp hB hbody hret
      Q seed placedStop placed m Bc mp hitPlaced earlyPlaced ownsA ownsB scratchB
      headRelation source ownSource ownDest
  let dep := texFixedSecondLiftBank P
    (rulerSingleCopyTable (packedRulerDouble a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)))
  let J := phaseSpliceTable Q dep placedStop (0:Fin 2)
  let mid := run J (phaseSpliceOldCfg 2 seed)
  have sameBefore := (runPhaseSpliceAtFirst Q dep placedStop (0:Fin 2) seed placed hitPlaced earlyPlaced).1
  have finalEq : final=⟨stop,y.tapeA,(mid (placed+m)).tapeB,y.headA,Bc-2⟩ := landFinal
  change (mid (placed+m)).tapeB (Bc-1)=y.tapeB (Bc-1) at keepReturn
  change (mid (placed+m)).tapeB Bc=y.tapeB Bc at keepChild
  change (∀ i<m,unitRulerBits (P.readB ((mid (placed+m)).tapeB (y.headB+Int.ofNat i)))=
    rulerTwoBits (decide (i=0)) (decide (i+1=m))) at ink
  change (∀ i≤m,ownsA (R (placed+i)).headA ∧ ownsB (R (placed+i)).headB ∧
    (R (placed+i)).tapeB (Bc-1)=y.tapeB (Bc-1) ∧
    (R (placed+i)).tapeB Bc=y.tapeB Bc) at depVisits
  rw [atPlaced] at finalEq keepReturn keepChild ink depVisits
  refine ⟨earlyFinal,?_,?_,?_,?_,?_,?_,?_,?_,depVisits,rewVisits⟩
  · rw [finalEq]
  · rw [finalEq]
  · rw [finalEq]
  · rw [finalEq]
  · rw [finalEq]; exact keepReturn
  · rw [finalEq]; exact keepChild
  · rw [finalEq]; exact ink
  · intro i hi
    have outerPrefix : R (cut+i)=phaseSpliceOldCfg 2 (mid (cut+i)) :=
      heldMid (cut+i) (by dsimp [placed]; omega)
    have innerPrefix : mid (cut+i)=phaseSpliceOldCfg 2 (run Q seed (cut+i)) :=
      sameBefore (cut+i) (by dsimp [placed]; omega)
    rw [outerPrefix,innerPrefix]
    exact visits i hi

end TwoTapes.Physical.Preparation
