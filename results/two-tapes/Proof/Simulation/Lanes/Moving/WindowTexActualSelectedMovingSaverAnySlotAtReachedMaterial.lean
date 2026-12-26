module
public import WindowTexActualMovingSlotRectGrantMaterial
public import WindowTexOriginalActualAllMovingSaverMeasured
public import WindowTexActualR6ConcreteFirstCounterMovingPreparationBanksMaterial
public import WindowTexActualEnlargedMovingSaverIncomingGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual reached saver on any genuinely allocated moving slot, retaining the exact selected fixed local bank and chart at the actual signed center. No future child execution. -/
theorem texActualSelectedMovingSaverAnySlotAtReachedMaterial {q p a b r k g : Nat}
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
    (∀ t≤paid,ownsA (run prep.saver seed t).headA∧ownsB (run prep.saver seed t).headB) ∧ paid=k*(6*m+3) :=by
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
  exact texOriginalActualAllMovingSaverMeasured hk hp hd hh hr hg D E lo hi filler base rfl A2 W m used mp fit atA atWall
    chart wall ownsA ownsB writesB aLease bLease save

end TwoTapes.Physical.Preparation
