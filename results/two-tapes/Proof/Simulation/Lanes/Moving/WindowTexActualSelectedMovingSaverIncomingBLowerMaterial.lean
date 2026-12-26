module
public import WindowTexActualSelectedMovingSaverAnySlotAtReachedMaterial
public import WindowTexActualSelectedMovingIncomingAnySlotAtReachedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualSelectedMovingSaverAnySlotAtReachedBLowerMaterial {q p a b r k g : Nat}
    (hk : 0<k) (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<r) (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (s K jSlot : Nat) (positive : 0<s) (Kroom : 8≤K) (live:jSlot<2^texShortScale s) (A1 Bp : Int) (used : Fin k→Nat)
    (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let m:=2^texShortExponent s
    let A2:=A1+Int.ofNat (jSlot*(K*m))
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    x.headA=A2 → x.headB=W+Int.ofNat (6*m) →
    (∀ j,used j≤m) →
    (∀ i<m,let w:=x.tapeA (A2+Int.ofNat i);lo w=decide (i=0)∧hi w=decide (i+1=m)) →
    (∀ j:Fin k,∀ i<m,(texEpochIncomingSlotDatum hp E (x.tapeA (A2+Int.ofNat i)) j).2=decide (i<used j)) →
    (∀ z,W+Int.ofNat (6*m)≤z → z≤W+Int.ofNat (8*m) → texEpochLaneGuideRead D hg (x.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D E filler
    let base:=phaseSpliceView (0:Fin 14) x
    let seed:=texActualFixedLanePrefixSeedMaterial base (k-1)
    let cost:=fun _ : Fin k=>(3*m+2)+m+(2*m+1)
    let paid:=texActualLaneClockMaterial cost k
    let y:=run prep.saver seed paid
    let S:=W+Int.ofNat (7*m+1)
    let field:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    (∀ t<paid,(run prep.saver seed t).state≠texOriginalActualAllMovingSaverStop k) ∧ y.state=texOriginalActualAllMovingSaverStop k ∧
    y.headA=A2 ∧ y.headB=W+Int.ofNat (6*m) ∧ y.tapeA=x.tapeA ∧ texEpochRecordLeftRead hg (y.tapeB S)=true ∧
    (∀ j i,i<m → field (y.tapeB (S+Int.ofNat i)) j=
      (if i<used j then (texEpochIncomingSlotDatum hp E (x.tapeA (A2+Int.ofNat i)) j).1 else filler,decide (i<used j))) ∧
    (∀ z,∀ j,texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (x.tapeB z) j) ∧
    (∀ z,z≠S → texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (x.tapeB z)) ∧
    (∀ z,(∀ i<m,z≠S+Int.ofNat i) → y.tapeB z=x.tapeB z) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z))) ∧
    (∀ t≤paid,ownsA (run prep.saver seed t).headA∧ownsB (run prep.saver seed t).headB) ∧ paid=k*(6*m+3) ∧
    (∀ t≤paid,W≤(run prep.saver seed t).headB) :=by
  intro L m A2 W lo hi atA atWall fit short marks wall aRect bRect prep base seed cost paid y S field
  obtain ⟨mp,_,_firstLease,leaseB,_,savedCap⟩:=
    texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have leaseA:=texActualMovingSlotRectGrantMaterial s K jSlot Kroom live A1 ownsA writesA aRect
  have chart (j:Fin k)(i:Nat)(h:i<m):let w:=base.tapeA (A2+Int.ofNat i)
      lo w=decide (i=0)∧hi w=decide (i+1=m)∧(texEpochIncomingSlotDatum hp E w j).2=decide (i<used j) :=
    ⟨(short i h).1,(short i h).2,marks j i h⟩
  have aLease : ∀ i<m,ownsA (A2+Int.ofNat i):=fun i h=>(leaseA i (by omega)).1
  have bLease : ∀ z,W+Int.ofNat (6*m)≤z → z≤W+Int.ofNat (8*m) → ownsB z:=by
    intro z low high
    have lower:W≤W+Int.ofNat (6*m):=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    exact (leaseB z (lower.trans low) (high.trans savedCap)).1
  have save (i:Nat)(hi:i<m):writesB (W+Int.ofNat (7*m+1)+Int.ofNat i):=by
    have bound:W+Int.ofNat (7*m+1)+Int.ofNat i≤W+Int.ofNat (8*m):=by
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul]
      omega
    have lower:W≤W+Int.ofNat (7*m+1)+Int.ofNat i:=by
      have h₁:W≤W+Int.ofNat (7*m+1):=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
      exact h₁.trans (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
    exact (leaseB _ lower (bound.trans savedCap)).2
  have actual:=texOriginalActualAllMovingSaverMeasured hk hp hd hh hr hg D E lo hi filler base rfl A2 W m used mp fit atA atWall
    chart wall ownsA (fun z=>ownsB z∧W≤z) writesB aLease
    (fun z lo hi=>⟨bLease z lo hi,(Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le (6*m)))).trans lo⟩) save
  obtain ⟨early,hit,a,b,echo,savedLeft,saved,guide,left,off,raw,visits,bill⟩:=actual
  exact ⟨early,hit,a,b,echo,savedLeft,saved,guide,left,off,raw,fun t ht=>⟨(visits t ht).1,(visits t ht).2.1⟩,bill,fun t ht=>(visits t ht).2.2⟩


theorem texActualSelectedMovingIncomingAnySlotAtReachedBLowerMaterial {q p a b r k g : Nat}
    (hk : 0<k) (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (s K jSlot : Nat) (positive : 0<s) (Kroom : 8≤K) (live:jSlot<2^texShortScale s) (A1 Bp : Int)
    (head:Fin k→Nat) (center:Fin k→Int) (sign : Fin k→Bool) (v : TexActualVirtualRecordMaterial k g)
    (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let m:=2^texShortExponent s
    let A2:=A1+Int.ofNat (jSlot*(K*m))
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((k+10+2)*m)
    let limit:=Bc-2
    x.headA=A2 → x.headB=W+Int.ofNat (6*m) →
    (∀ l,2*m≤head l∧head l≤4*m) →
    (∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=v.head l) →
    (∀ l i,i≤6*m → texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (W+Int.ofNat i))) l=
      (v.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
       decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=v.head l))) →
    (∀ l,texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l) →
    (∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (x.tapeA (A2+Int.ofNat i))
      rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)) →
    (∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (x.tapeA (A2+Int.ofNat i))))=decide (i=0)) →
    (∀ i≤4*m,texEpochSlotOneWindowCap (x.tapeA (A2+Int.ofNat i))=decide (i=4*m)) →
    (∀ i≤6*m,texEpochRecordLeftRead hg (x.tapeB (W+Int.ofNat i))=decide (i=0)) →
    (∀ i≤6*m,texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) →
    (∀ (l : Fin k) z,W+Int.ofNat (6*m)<z → z≤limit → texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc=false) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let high:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let q0:=texActualMovingIncomingUniformCountMaterial k
    let launch:Fin q0:=⟨0,by unfold q0 texActualMovingIncomingUniformCountMaterial; omega⟩
    let base:=phaseSpliceView launch x
    let incoming:=texActualAllMovingIncomingTableMaterial hk hp hd hh hr hg D E low high slotLow
    let seed:=texActualFixedLanePrefixSeedMaterial base (k-1)
    let cost:=fun j:Fin k=>texActualMovingIncomingLaneCostMaterial W m (head j) j.val (sign j)
    let paid:=texActualLaneClockMaterial cost k
    let y:=run incoming seed paid
    paid≤k*(44*m+2*k+10) ∧ (∀ l,0<cost l) ∧
    TexActualMovingIncomingPrefixMaterial hp E D hg launch A2 W limit m head sign v base k (phaseSpliceView launch y) ∧
    (y.state=texActualR6MovingIncomingPositiveStopMaterial k ∨ y.state=texActualR6MovingIncomingNegativeStopMaterial k) ∧
    (∀ t<paid,(run incoming seed t).state≠texActualR6MovingIncomingPositiveStopMaterial k ∧
      (run incoming seed t).state≠texActualR6MovingIncomingNegativeStopMaterial k) ∧
    (∀ t≤paid,ownsA (run incoming seed t).headA∧ownsB (run incoming seed t).headB) ∧
    (∀ t≤paid,W≤(run incoming seed t).headB) :=by
  intro L m A2 W Bc limit atA atB within headValue wChart signChart short slot cap left wall outside aRect bRect
    low high slotLow q0 launch base incoming seed cost paid y
  obtain ⟨mp,_,_firstLease,leaseB,signFit,savedFit⟩:=
    texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have leaseA:=texActualMovingSlotRectGrantMaterial s K jSlot Kroom live A1 ownsA writesA aRect
  have bLease (l:Fin k)(z:Int)(lo:W≤z)(hi:z≤W+Int.ofNat (8*m+1+l.val)):ownsB z:=
    (leaseB z lo (hi.trans (signFit l))).1
  have windowGrant (i:Nat)(hi:i≤6*m):writesB (W+Int.ofNat i):=by
    have lower:W≤W+Int.ofNat i:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have upper:W+Int.ofNat i≤W+Int.ofNat (8*m):=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
    exact (leaseB _ lower (upper.trans savedFit)).2
  have actual:=texActualAllMovingIncomingMeasuredMaterial hN hw ha hA hp hd hh hr hg D E A2 W limit m mp head sign center v
    base hk rfl atA atB within headValue wChart signChart short slot cap left wall outside ownsA (fun z=>ownsB z∧W≤z) writesA writesB leaseA
    (fun l z lo hi=>⟨bLease l z lo hi,lo⟩) windowGrant
  obtain ⟨bill,positive,chart,hit,early,visits⟩:=actual
  exact ⟨bill,positive,chart,hit,early,fun t ht=>⟨(visits t ht).1,(visits t ht).2.1⟩,fun t ht=>(visits t ht).2.2⟩


end TwoTapes.Physical.Preparation
