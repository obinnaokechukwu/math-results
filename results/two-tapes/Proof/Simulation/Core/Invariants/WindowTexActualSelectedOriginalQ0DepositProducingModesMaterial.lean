module
public import WindowTexActualSelectedDepositProducingModeRowsMaterial
public import WindowUnarySignedRulerDrive
import Lean.Elab.Tactic.Omega
public import WindowTexFixedActualOriginalExpandedMeasuredAfter146WithExteriorMaterial
public import WindowTexFixedActualWidth145ToDepositRewindWithExteriorMaterial
public import WindowTexFixedActualOriginalQ0ThroughDepositRewindWithHeaderFirstMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual two-mode deposit and immediately spliced A-only
rewind, on the same selected row bank. The old prefix, actual
producing m ticks and later rewind all occupy disjoint ranges.
The final deposit output is a real row, not a postulated marker. -/
theorem texActualSelectedDepositProducingRowsThroughRewindMaterial {q a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table q (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (c : Configuration q (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (gate : Fin q) (cut m : Nat) (Bc : Int) (positive : 0<m)
    (hit : (run old c cut).state=gate)
    (earlier : ∀ t<cut,(run old c t).state≠gate)
    (ownsA ownsB scratchB : Int→Prop) :
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let y := run old c cut
    y.headB+Int.ofNat (m+1)=Bc →
    (∀ i<m,let w:=P.readA (y.tapeA (y.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ i<m,ownsA (y.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (y.headB+Int.ofNat i) ∧ scratchB (y.headB+Int.ofNat i)) →
    let dep := texFixedSecondLiftBank P
      (rulerSingleCopyTable (packedRulerDouble a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)))
    let J := phaseSpliceTable old dep gate (0 : Fin 2)
    let _M := run J (phaseSpliceOldCfg 2 c)
    let shortLoA := fun w=>rulerLowBit (unitRulerBits (P.readA w))
    let rewind := signedRulerDriveTable (b:=TexFixedSecondFullB p b) shortLoA .left .stay false
    let T := phaseSpliceTable J rewind (phaseSpliceNewMode q (1 : Fin 2)) (0 : Fin 2)
    let R := run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    (∀ t≤cut,(R t).state.val<q) ∧
    (∀ i<m,(R (cut+i)).headB=y.headB+Int.ofNat i ∧
      (R (cut+i+1)).state.val=(if i+1=m then q+1 else q)) ∧
    (∀ t,cut+m<t→q+2≤(R t).state.val) := by
  intro P y headRel chart ownA ownB dep J M shortLoA rewind T R
  obtain ⟨before,produced,_endpoint⟩:=texActualSelectedDepositProducingModeRowsMaterial ha0 hb0 ha hb hA hr hp hB hbody hret
    old c gate cut m Bc positive hit earlier ownsA ownsB scratchB headRel chart ownA ownB
  obtain ⟨firstDep,hitDep,_,_,_,_⟩:=texFixedConcretePostPlacementDepositConsumer ha0 hb0 ha hb hA hr hp hB hbody hret
    old c gate cut m Bc positive hit earlier ownsA ownsB scratchB headRel chart ownA ownB
  have splice:=runPhaseSpliceAtFirst J rewind (phaseSpliceNewMode q (1:Fin 2)) (0:Fin 2)
    (phaseSpliceOldCfg 2 c) (cut+m) hitDep firstDep
  have held (t : Nat) (ht : t≤cut+m) : R t=phaseSpliceOldCfg 2 (M t) := splice.1 t ht
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [held t (by omega)]
    exact before t ht
  · intro i hi
    have atScan:=held (cut+i) (by omega)
    have atOutput:=held (cut+i+1) (by omega)
    rw [atScan,atOutput]
    exact produced i hi
  · intro t ht
    let i:=t-(cut+m)-1
    have clock : cut+m+(i+1)=t := by dsimp [i]; omega
    have after:=splice.2 i
    rw [clock] at after
    have witnessed : R t=phaseSpliceNewCfg (q+2) (run rewind (phaseSpliceView (0:Fin 2) (M (cut+m))) (i+1)) := after
    rw [witnessed]
    change q+2≤q+2+_
    omega

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Bind the actual q145 reached placement to the producing
short-ruler B-deposit modes on the same expanded original table. -/
theorem texActualSelectedExpandedDepositProducingModesMaterial {a b r p : Nat}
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
    let q := 146+(18+4*(n+1))
    let T := texFixedActualOriginalExpandedAfter146MeasuredMaterial ha0 hb0 ha hb hA hr hp hB hbody hret old n
    let R := run T (texFixedActualOriginalExpandedSeedMaterial n c)
    let placement := 4*(L+L)+1+(n+1)*(m+m)
    let placed := cut+placement
    (∀ t≤placed,(R t).state.val<q) ∧
    (∀ i<m,(R (placed+i)).headB=B0+Int.ofNat i ∧
      (R (placed+i+1)).state.val=(if i+1=m then q+1 else q)) ∧
    (∀ t,placed+m<t→q+2≤(R t).state.val) := by
  intro P shortLoA shortHiA longLo longHi x B0 Bc long short aGrant bGrant writeGrant
    q T R placement placed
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
  obtain ⟨before,produced,after⟩:=texActualSelectedDepositProducingRowsThroughRewindMaterial ha0 hb0 ha hb hA hr hp hB hbody hret
    Q seed placedStop placed m Bc mp hitPlaced earlyPlaced ownsA ownsB scratchB headRelation source ownSource ownDest
  refine ⟨before,?_,after⟩
  intro i hi
  obtain ⟨head,mode⟩:=produced i hi
  refine ⟨?_,mode⟩
  change (R (placed+i)).headB=y.headB+Int.ofNat i at head
  rw [atPlaced] at head
  exact head

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual width interpose has already returned to the reached
q145. Its upper region executes the same measured deposit producer,
with exact head addresses and actual numeric producing mode ranges. -/
theorem texActualSelectedWidthDepositProducingModesMaterial {a b r p : Nat}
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
    let q := 146+(18+4*(k+1))
    let T := texFixedActualOriginalExpandedWidthTableMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k
    let R := run T z
    let placement := 4*(L+L)+1+(k+1)*(m+m)
    (∀ t≤placement,(R t).state.val<q) ∧
    (∀ i<m,(R (placement+i)).headB=B0+Int.ofNat i ∧
      (R (placement+i+1)).state.val=(if i+1=m then q+1 else q)) ∧
    (∀ t,placement+m<t→q+2≤(R t).state.val) := by
  intro P B0 Bc long short aGrant bGrant writeGrant q T R placement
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
  obtain ⟨before,produced,after⟩:=texActualSelectedExpandedDepositProducingModesMaterial hw hb0 ha hb hA hr hp hB hbody hret
    F x 0 k L m mp fits rfl (fun t ht=>(Nat.not_lt_zero t ht).elim)
    ownsA ownsB scratchB long short aGrant bGrant writeGrant
  simp only [Nat.zero_add] at before produced after
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [same t]
    exact before t ht
  · intro i hi
    rw [same (placement+i),same (placement+i+1)]
    exact produced i hi
  · intro t ht
    rw [same t]
    exact after t ht

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original entered q0 has one measured physical deposit
producer interval. Earlier width/return rows are disjoint from both
producer addresses; the actual m paid outputs are precisely the
addressed B scan (including final producing tick); later rows stay
above that producer. This is the actual selected width host. -/
theorem texActualSelectedOriginalQ0DepositProducingModesMaterial {n a b r p : Nat}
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
    let placement := 4*(L+L)+1+(k+1)*(m+m)
    let q:=146+(18+4*(k+1))
    let depositAt:=paid+placement
    (∀ t<paid,(R t).state.val≠145) ∧ out.state.val=145 ∧
    (∀ t≤depositAt,(R t).state.val<q ∨ q+2≤(R t).state.val) ∧
    (∀ i<m,(R (depositAt+i)).headB=B0+Int.ofNat i ∧
      (R (depositAt+i+1)).state.val=(if i+1=m then q+1 else q)) ∧
    (∀ t,depositAt+m<t→q+2≤(R t).state.val) ∧
    (∀ t<depositAt+m,(R t).state.val≠q+3) ∧
    (∀ t≤depositAt,(R t).state.val<q ∨ (q+4≤(R t).state.val ∧ (R t).state.val<q+13)) ∧
    (∀ t,depositAt+m<t→q+2≤(R t).state.val ∧ (R t).state.val<q+4) := by
  intro base c raw U L e q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit localSeed
  obtain ⟨first,late,clock,earlier,hit,atA,atB,long,short,_width,_hdr⟩ :=
    texFixedActualOriginalQ0WidthFirst145WithHeaderFirstMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
  refine ⟨first,late,clock,?_⟩
  intro T mount R m localPaid paid out B0 placement q depositAt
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
  obtain ⟨before,produced,after⟩:=texActualSelectedWidthDepositProducingModesMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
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
  let F := texFixedActualOriginalRefinedFin146 hw hb0 ha hb hA hr hp hB hbody hret base
  let old := texFixedActualOriginalExpandedAfter146MeasuredMaterial hw hb0 ha hb hA hr hp hB hbody hret F k
  let x : Configuration 146 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b) :=
    ⟨145,out.tapeA,out.tapeB,out.headA,out.headB⟩
  let origin := texFixedActualOriginalExpandedSeedMaterial k x
  have seedEq : out=texWidthRepeatableOldView (p:=8) origin := by
    exact congrArg (fun j=>({state:=j,tapeA:=out.tapeA,tapeB:=out.tapeB,headA:=out.headA,headB:=out.headB} :
      Configuration (146+(18+4*(k+1))+2+2+1+8) _ _)) (Fin.ext at145)
  have upper (i : Nat) : (run T out i).state.val<q+4 := by
    have same : run T out i=texWidthRepeatableOldView (p:=8) (run old origin i) := by
      rw [seedEq]
      exact texFixedActualOriginalExpandedPostWidthRunMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret
        base k origin (by change 116≤145; decide) i
    rw [same]
    exact (run old origin i).state.isLt
  refine ⟨first145,at145,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases small : t≤paid
    · rcases barrier t small with low|high
      · left
        dsimp [q]
        omega
      · right
        dsimp [q]
        omega
    · let i:=t-paid
      have clock : paid+i=t := by dsimp [i]; omega
      have cap : i≤placement := by dsimp [depositAt,i] at *; omega
      have same:=tail i
      rw [clock] at same
      rw [same]
      exact Or.inl (before i cap)
  · intro i hi
    have time : depositAt+i=paid+(placement+i) := by dsimp [depositAt]; omega
    have next : depositAt+i+1=paid+(placement+i+1) := by dsimp [depositAt]; omega
    obtain ⟨head,mode⟩:=produced i hi
    rw [bHome] at head
    constructor
    · rw [time,tail]
      exact head
    · rw [next,tail]
      exact mode
  · intro t ht
    let i:=t-paid
    have clock : paid+i=t := by dsimp [depositAt,i] at *; omega
    have cap : placement+m<i := by dsimp [depositAt,i] at *; omega
    have same:=tail i
    rw [clock] at same
    rw [same]
    exact after i cap
  · intro t ht bad
    by_cases small : t≤paid
    · rcases barrier t small with low|high
      · dsimp [q] at bad
        omega
      · dsimp [q] at bad
        omega
    · by_cases preDeposit : t≤depositAt
      · let i:=t-paid
        have clock : paid+i=t := by dsimp [i]; omega
        have cap : i≤placement := by dsimp [depositAt,i] at *; omega
        have same:=tail i
        rw [clock] at same
        rw [same] at bad
        have low : (run T out i).state.val<q := before i cap
        change (run T out i).state.val=q+3 at bad
        omega
      · let i:=t-depositAt-1
        have cap : i<m := by dsimp [i] at *; omega
        have clock : depositAt+i+1=t := by dsimp [i]; omega
        have date : depositAt+i+1=paid+(placement+i+1) := by dsimp [depositAt]; omega
        have same:=tail (placement+i+1)
        rw [←date,clock] at same
        rw [same] at bad
        have mode : (run T out (placement+i+1)).state.val=(if i+1=m then q+1 else q) :=
          (produced i cap).2
        change (run T out (placement+i+1)).state.val=q+3 at bad
        by_cases final : i+1=m
        · rw [ite_eq_left final] at mode
          omega
        · rw [ite_eq_right final] at mode
          omega
  · intro t ht
    by_cases small : t≤paid
    · rcases barrier t small with low|high
      · left
        dsimp [q]
        omega
      · right
        refine ⟨?_,?_⟩
        · dsimp [q]
          omega
        · exact (R t).state.isLt
    · let i:=t-paid
      have clock : paid+i=t := by dsimp [i]; omega
      have cap : i≤placement := by dsimp [depositAt,i] at *; omega
      have same:=tail i
      rw [clock] at same
      rw [same]
      exact Or.inl (before i cap)
  · intro t ht
    let i:=t-paid
    have clock : paid+i=t := by dsimp [depositAt,i] at *; omega
    have cap : placement+m<i := by dsimp [depositAt,i] at *; omega
    have same:=tail i
    rw [clock] at same
    rw [same]
    exact ⟨after i cap,upper i⟩

end TwoTapes.Physical.Preparation
