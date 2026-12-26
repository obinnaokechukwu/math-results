module
public import WindowTexActualEnlargedPlacementAfter146ChronologyMaterial
public import WindowTexFixedActualOriginalExpandedMeasuredAfter146WithExteriorMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexFixedActualWidth145ToDepositRewindWithExteriorMaterial
public import WindowTexFixedActualOriginalQ0ThroughDepositRewindWithHeaderFirstMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original expanded after146 full raw table has the
same real placement prefix before deposit and rewind, by
native measured first-stop splice. W-producing chronology is
transported through those exact raw finite views. -/
theorem texActualEnlargedExpandedAfter146PlacementChronologyMaterial {a b r p : Nat}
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
    let _Bc := x.headB+Int.ofNat (4*L+1+(n+2)*m)
    (∀ i<L,let w:=x.tapeA (x.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L)) →
    (∀ i<m,let w:=x.tapeA (x.headA+Int.ofNat i)
      shortLoA w=decide (i=0) ∧ shortHiA w=decide (i+1=m)) →
    (∀ i<L,ownsA (x.headA+Int.ofNat i)) →
    (∀ i≤4*L+1+((n+1)*m-1),ownsB (x.headB+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    let _q := 146+(18+4*(n+1))
    let T := texFixedActualOriginalExpandedAfter146MeasuredMaterial ha0 hb0 ha hb hA hr hp hB hbody hret old n
    let R := run T (texFixedActualOriginalExpandedSeedMaterial n c)
    let placement := 4*(L+L)+1+(n+1)*(m+m)
    let _placed := cut+placement
    let start:=cut+(4*(L+L)+1)
    let W:=x.headB+Int.ofNat (4*L+1)
    (∀ t≤start,(R t).state.val<146+18) ∧
    (∀ j≤n,∀ i<m,let t:=start+j*(m+m)+i
      (R t).headA=x.headA+Int.ofNat i ∧ (R t).headB=W+Int.ofNat (j*m+i) ∧
      shortLoA ((R t).tapeA ((R t).headA))=decide (i=0) ∧
      (R (t+1)).state.val=146+18+4*j+(if i+1=m then 1 else 0)) ∧
    (∀ j≤n,∀ i<m,let v:=(R (start+j*(m+m)+m+i+1)).state.val
      146+18+4*j+2≤v ∧ v≤146+18+4*j+3) := by
  intro P shortLoA shortHiA longLo longHi x B0 Bc long short aGrant bGrant writeGrant
    q T R placement placed start W
  let psize := 18+4*(n+1)
  let Q := texFixedActualExpandedPlacementTableMaterial ha hA hr n old
  let placedStop := phaseSpliceNewMode 146 (⟨psize-1,by dsimp [psize]; omega⟩ : Fin psize)
  let seed := phaseSpliceOldCfg psize c
  let y := run Q seed placed
  obtain ⟨_,earlyPlaced,land,_visits,headRelation,source,ownSource,_,_⟩ :=
    texFixedActualExpandedPlacementReachedLowMaterial ha hA hr old c cut n L m mp fits hit first
      ownsA ownsB long short aGrant bGrant
  have atPlaced : y=⟨placedStop,x.tapeA,x.tapeB,x.headA,B0⟩ := land
  have hitPlaced : y.state=placedStop := congrArg (fun z : Configuration q _ _=>z.state) atPlaced
  have ownDest (i : Nat) (hi : i<m) : ownsB (y.headB+Int.ofNat i) ∧ scratchB (y.headB+Int.ofNat i) := by
    rw [atPlaced]
    exact writeGrant i hi
  obtain ⟨heldMid,_,_,_,_,_,_,_,_⟩:=
    texFixedConcreteFirstPlacementToFixedShortHighConsumerWithExterior ha0 hb0 ha hb hA hr hp hB hbody hret
      Q seed placedStop placed m Bc mp hitPlaced earlyPlaced ownsA ownsB scratchB
      headRelation source ownSource ownDest
  let dep:=texFixedSecondLiftBank P
    (rulerSingleCopyTable (packedRulerDouble a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)))
  let J:=phaseSpliceTable Q dep placedStop (0:Fin 2)
  let mid:=run J (phaseSpliceOldCfg 2 seed)
  have sameBefore:=(runPhaseSpliceAtFirst Q dep placedStop (0:Fin 2) seed placed hitPlaced earlyPlaced).1
  have prefixRun (t : Nat) (ht : t≤placed) : R t=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (run Q seed t)) := by
    have outer : R t=phaseSpliceOldCfg 2 (mid t) := heldMid t (by omega)
    have inner : mid t=phaseSpliceOldCfg 2 (run Q seed t) := sameBefore t ht
    rw [outer,inner]
  have localChron:=texActualEnlargedPlacementAfter146ChronologyMaterial old c cut n L m mp fits hit first longLo longHi shortLoA shortHiA long short
  have bound (j : Nat) (hj : j≤n) : j*(m+m)+(m+m)≤(n+1)*(m+m) := by
    have h:=Nat.mul_le_mul_right (m+m) (Nat.succ_le_succ hj)
    rw [Nat.succ_mul] at h
    exact h
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have inside : t≤placed := by dsimp [placed,placement,start] at *; omega
    rw [prefixRun t inside]
    exact localChron.1 t ht
  · intro j hj i hi t
    have b:=bound j hj
    have inside : t+1≤placed := by dsimp [t,start,placed,placement]; omega
    rw [prefixRun t (by omega),prefixRun (t+1) inside]
    exact localChron.2.1 j hj i hi
  · intro j hj i hi
    dsimp only
    have b:=bound j hj
    have inside : start+j*(m+m)+m+i+1≤placed := by dsimp [start,placed,placement]; omega
    rw [prefixRun _ inside]
    exact localChron.2.2 j hj i hi

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual width-interposed q145 on the selected fixed host.
The true measured placement chronology through Fin146-expanded
raw is transported by existing width post-header replay, with
unchanged numeric producers and exact short ruler reads. -/
theorem texActualEnlargedWidthPlacementChronologyAt145Material {a b r p : Nat}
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
    let _P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let B0 := z.headB+Int.ofNat (4*L+1+((k+1)*m-1))
    let _Bc := z.headB+Int.ofNat (4*L+1+(k+2)*m)
    (∀ i<L,let w:=z.tapeA (z.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) →
    (∀ i<m,let w:=texFixedSecondARead ha hA hr (z.tapeA (z.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ i<L,ownsA (z.headA+Int.ofNat i)) →
    (∀ i≤4*L+1+((k+1)*m-1),ownsB (z.headB+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    let _q := 146+(18+4*(k+1))
    let T := texFixedActualOriginalExpandedWidthTableMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k
    let R := run T z
    let _placement := 4*(L+L)+1+(k+1)*(m+m)
    let start:=4*(L+L)+1
    let W:=z.headB+Int.ofNat (4*L+1)
    (∀ t≤start,(R t).state.val<146+18) ∧
    (∀ j≤k,∀ i<m,let t:=start+j*(m+m)+i
      (R t).headA=z.headA+Int.ofNat i ∧ (R t).headB=W+Int.ofNat (j*m+i) ∧
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr ((R t).tapeA ((R t).headA))))=decide (i=0) ∧
      (R (t+1)).state.val=146+18+4*j+(if i+1=m then 1 else 0)) ∧
    (∀ j≤k,∀ i<m,let v:=(R (start+j*(m+m)+m+i+1)).state.val
      146+18+4*j+2≤v ∧ v≤146+18+4*j+3) := by
  intro P B0 Bc long short aGrant bGrant writeGrant q T R placement start W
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
  obtain ⟨before,produced,reverseRows⟩:=texActualEnlargedExpandedAfter146PlacementChronologyMaterial hw hb0 ha hb hA hr hp hB hbody hret
    F x 0 k L m mp fits rfl (fun t ht=>(Nat.not_lt_zero t ht).elim)
    ownsA ownsB scratchB long short aGrant bGrant writeGrant
  simp only [Nat.zero_add] at before produced reverseRows
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [same t]
    exact before t ht
  · intro j hj i hi t
    rw [same t,same (t+1)]
    exact produced j hj i hi
  · intro j hj i hi
    dsimp only
    rw [same (start+j*(m+m)+m+i+1)]
    exact reverseRows j hj i hi

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact same true selected q0 to reached width q145 followed by
actual placement short pair chronology. Earlier width rows exclude
placement producer states, not inferred from endpoint geometry. -/
theorem texActualEnlargedOriginalQ0PlacementChronologyMaterial {n a b r p : Nat}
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
    let _B0 := c.headB+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*m-1))
    let placement := 4*(L+L)+1+(k+1)*(m+m)
    let q:=146+(18+4*(k+1))
    let _depositAt:=paid+placement
    let beginShort:=paid+4*(L+L)+1
    let W:=c.headB+Int.ofNat s+Int.ofNat (4*L+1)
    (∀ t<paid,(R t).state.val≠145) ∧ out.state.val=145 ∧
    (∀ t≤beginShort,(R t).state.val<146+18 ∨ q+4≤(R t).state.val) ∧
    (∀ j≤k,∀ i<m,let t:=beginShort+j*(m+m)+i
      (R t).headA=c.headA+Int.ofNat i ∧ (R t).headB=W+Int.ofNat (j*m+i) ∧
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr ((R t).tapeA ((R t).headA))))=decide (i=0) ∧
      (R (t+1)).state.val=146+18+4*j+(if i+1=m then 1 else 0)) ∧
    (∀ j≤k,∀ i<m,let v:=(R (beginShort+j*(m+m)+m+i+1)).state.val
      146+18+4*j+2≤v ∧ v≤146+18+4*j+3) := by
  intro base c raw U L e q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit localSeed
  obtain ⟨first,late,clock,earlier,hit,atA,atB,long,short,_width,_hdr⟩ :=
    texFixedActualOriginalQ0WidthFirst145WithHeaderFirstMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
  refine ⟨first,late,clock,?_⟩
  intro T mount R m localPaid paid out B0 placement q depositAt beginShort W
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
  obtain ⟨before,produced,reverseRows⟩:=texActualEnlargedWidthPlacementChronologyAt145Material ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
    base k L m pos fit out at145 ownsA ownsB scratchB long short aGrant bGrant writeGrant
  have tail (i : Nat) : R (paid+i)=run T out i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change step T (R (paid+i))=step T (run T out i)
      rw [ih]
  have seedLow : initial.state.val<146 := by
    change localSeed.state.val<146
    have h := localSeed.state.isLt
    omega
  have barrier (t : Nat) (ht : t≤paid) : (R t).state.val<146 ∨
      146+(18+4*(k+1))+2+2≤(R t).state.val :=
    texFixedActualWidthBefore145ExcludesPlacementMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
      base k initial seedLow paid first145 t ht
  refine ⟨first145,at145,?_,?_,?_⟩
  · intro t ht
    by_cases small : t≤paid
    · rcases barrier t small with low|high
      · exact Or.inl (by omega)
      · exact Or.inr high
    · let i:=t-paid
      have clock : paid+i=t := by dsimp [i]; omega
      have cap : i≤4*(L+L)+1 := by dsimp [beginShort,i] at *; omega
      have same:=tail i
      rw [clock] at same
      rw [same]
      exact Or.inl (before i cap)
  · intro j hj i hi t
    have date : t=paid+(4*(L+L)+1+j*(m+m)+i) := by dsimp [t,beginShort]; omega
    have next : t+1=paid+(4*(L+L)+1+j*(m+m)+i+1) := by omega
    obtain ⟨atHeadA,atHeadB,low,mode⟩:=produced j hj i hi
    rw [aHome] at atHeadA
    rw [bHome] at atHeadB
    refine ⟨?_,?_,?_,?_⟩
    · rw [date,tail]
      exact atHeadA
    · rw [date,tail]
      exact atHeadB
    · rw [date,tail]
      exact low
    · rw [next,tail]
      exact mode
  · intro j hj i hi
    dsimp only
    have date : beginShort+j*(m+m)+m+i+1=paid+(4*(L+L)+1+j*(m+m)+m+i+1) := by
      dsimp [beginShort]
      omega
    rw [date,tail]
    exact reverseRows j hj i hi

end TwoTapes.Physical.Preparation
