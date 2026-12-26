module
public import WindowTexActualMovingSlotRectGrantMaterial
public import WindowTexActualR6EpochSentinelCueOnlySaverMeasuredWorkMaterial
public import WindowTexActualAllMovingIncomingMeasuredMaterial
public import WindowTexActualEnlargedMovingSaverIncomingGrantsMaterial
public import WindowTexActualR6MovingPrefixStaticMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual reached incoming on any genuinely allocated moving slot, retaining the exact selected fixed local bank and chart at the actual signed center. No future child execution. -/
theorem texActualSelectedMovingIncomingAnySlotNarrowAExteriorMaterial {q p a b r k g : Nat}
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
    let _y:=run incoming seed paid
    (∀ t≤paid,A2≤(run incoming seed t).headA ∧ (run incoming seed t).headA≤A2+Int.ofNat (4*m)) ∧
    (∀ t≤paid,∀ z,z<A2∨A2+Int.ofNat (4*m)<z → (run incoming seed t).tapeA z=x.tapeA z) :=by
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
  let narrow (z:Int):=A2≤z∧z≤A2+Int.ofNat (4*m)
  have narrowLease (i:Nat)(hi:i≤4*m):narrow (A2+Int.ofNat i)∧writesA (A2+Int.ofNat i):=by
    refine ⟨?_,(leaseA i hi).2⟩
    unfold narrow
    simp only [Int.ofNat_eq_natCast]
    omega
  have measured:=texActualAllMovingIncomingMeasuredMaterial hN hw ha hA hp hd hh hr hg D E A2 W limit m mp head sign center v
    base hk rfl atA atB within headValue wChart signChart short slot cap left wall outside narrow ownsB writesA writesB narrowLease bLease windowGrant
  have visits (t:Nat)(ht:t≤paid):A2≤(run incoming seed t).headA∧(run incoming seed t).headA≤A2+Int.ofNat (4*m):=
    (measured.2.2.2.2.2 t ht).1
  refine ⟨visits,?_⟩
  intro t
  induction t with
  | zero =>
    intro _ z _
    have held:seed.tapeA=base.tapeA:=(texActualMovingLaneSeedFieldsMaterial base (k-1)).2.1
    exact congrFun held z
  | succ t ih =>
    intro ht z off
    have prev:t≤paid:=by omega
    let c:=run incoming seed t
    have visited:A2≤c.headA∧c.headA≤A2+Int.ofNat (4*m):=visits t prev
    have away:z≠c.headA:=by omega
    change overwrite c.tapeA c.headA (incoming c.state (c.tapeA c.headA) (c.tapeB c.headB)).writeA z=x.tapeA z
    rw [overwrite,ite_eq_right away]
    exact ih prev z off

end TwoTapes.Physical.Preparation
