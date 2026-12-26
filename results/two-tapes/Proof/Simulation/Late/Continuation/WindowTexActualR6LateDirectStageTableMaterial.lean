module
public import WindowTexOriginalActualLateDirectNextEntryStages
public import WindowTexActualSelectedFirstStageAReadCoreMaterial
public import WindowTexActualSelectedFirstStageCarrierMaterial
public import WindowTexActualSuccessShiftCapPairMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual late range2 staging body, not the initial mirror
consumer. Literal 15 physical staging modes and 11n+1 actual
serial lane modes. Native actual stage theorem supplies the same
three-predicate per-track row; source-start5 is fixed. -/
def texActualR6LateDirectStageTableMaterial {p h b k g r ar:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (E:Fin p≃TexOriginalLogicalRecord k g) (kp:0<k) (gr:0<r)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) ar)
    (shortLoB shortHiB:Fin ar→Bool) (shortLo shortHi slotLo:Fin (2*TexChildHeaderAlphabet h)→Bool)
    (home headerLast:Fin (TexOriginalSharedFrameB p b)→Bool) :
    Table (15+(11*k+1)) (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b) :=
    let old := stationarySlotOld (h:=TexOriginalDirectDonorA p h) (by decide : 0<2)
    let clear := fun w=>stationarySlotWord (0:Fin 2) (old w)
    let mark := fun w=>stationarySlotWord (1:Fin 2) (old w)
    let oldLow := fun w=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp w))
    let low := fun w=>oldLow (old w)
    let bHome := fun w=>home (stationarySlotOld gr w)
    let bLast := fun w=>headerLast (stationarySlotOld gr w)
    let seek := texOriginalSiblingCounterHighSeek (a:=2*TexOriginalDirectDonorA p h) F.hi
    let nav := texSlotKNavTable 4 (fun x _ _=>clear x) (fun w=>shortLoB (F.oldWord w)) (fun w=>shortHiB (F.oldWord w))
    let finish := texOriginalDirectFinishFreshRecordHigh (b:=r*TexOriginalSharedFrameB p b) mark
    let author := phaseSpliceTable nav finish (4:Fin 5) (0:Fin 3)
    let T := phaseSpliceTable seek author (1:Fin 2) (phaseSpliceOldMode 3 (0:Fin 5))
    let prepared := phaseSpliceNewMode 2 (phaseSpliceNewMode 5 (2:Fin 3))
    let rewind := texOriginalWritebackParkedALeftTable (b:=r*TexOriginalSharedFrameB p b) low
    let parent := texDirectSuffixStationaryInletTable (a:=2*TexOriginalDirectDonorA p h) bHome bLast
    let inlet := phaseSpliceTable rewind parent (1:Fin 2) (0:Fin 3)
    let S := phaseSpliceTable T inlet prepared (phaseSpliceOldMode 3 (0:Fin 2))
    let done:=phaseSpliceNewMode 10 (phaseSpliceNewMode 2 (2:Fin 3))
    let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let lane := fun j : Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
      (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
      (fun x=>shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (fun x=>shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (fun x=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (texOriginalDirectEndpointSelectedStageTable hp hd hh hr E j) home headerLast
    let bank := texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane))
    phaseSpliceTable S bank done (texOriginalFailedDirectLaneImage (⟨0,kp⟩:Fin k) (5:Fin 11))

/-- Actual original late stage native measured wrapper. No new
source or per-lane virtual state is supplied. Its exact physical
A record data, end marker, B hold, visits and clock are unchanged. -/
theorem texActualR6LateDirectStageMeasuredMaterial {p h b k g r ar : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (kp : 0<k) (gr : 0<r)
    (F : TexSlotCounterLens (r*TexOriginalSharedFrameB p b) ar)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (entry : c.state=0)
    (Aj Bp Bc ALo B0 : Int) (u m s L : Nat)
    (up : 0<u) (mp : 0<m) (sp : 0<s)
    (atA : c.headA=Aj) (atB : c.headB=ALo)
    (arithHigh : ALo+Int.ofNat (u-1)=Bc-2)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (arithChart : ∀ i<u,F.hi (c.tapeB (ALo+Int.ofNat i))=decide (i+1=u))
    (shortLoB shortHiB : Fin ar → Bool)
    (shortChart : ∀ i<m,let w:=F.oldWord (c.tapeB (B0+Int.ofNat i))
      shortLoB w=decide (i=0) ∧ shortHiB w=decide (i+1=m))
    (center : Fin k → Nat) (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (shortLo shortHi slotLo : Fin (2*TexChildHeaderAlphabet h) → Bool)
    (home headerLast : Fin (TexOriginalSharedFrameB p b) → Bool)
    (bSpan : Bp≤Bc-2)
    (homeCorridor : ∀ z,Bp≤z → z≤Bc-2 → home (stationarySlotOld gr (c.tapeB z))=decide (z=Bp))
    (homeChart : ∀ i≤s+4*L,home (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))=decide (i=0))
    (header : ∀ i<s,headerLast (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))=decide (i+1=s))
    (loChart : ∀ i<m,shortLo (stationaryTaggedSlotOld hp
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2)
        (c.tapeA (Aj+Int.ofNat i)))))=decide (i=0))
    (hiChart : ∀ i<m,shortHi (stationaryTaggedSlotOld hp
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2)
        (c.tapeA (Aj+Int.ofNat i)))))=decide (i+1=m))
    (slotGuide : ∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → slotLo
      (stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp
        (stationarySlotOld (by decide : 0<2) (c.tapeA z))))=decide (z=Aj))
    (marked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
    (ownsA ownsB writeA : Int → Prop)
    (slot : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i))
    (arithLease : ∀ i<u,ownsB (ALo+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (homeLease : ∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i)) :
    let V:=texActualR6LateDirectStageTableMaterial hp hd hh hr E kp gr F shortLoB shortHiB shortLo shortHi slotLo home headerLast
    let readView:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let R:=run V (phaseSpliceOldCfg (11*k+1) (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 c)))
    let cut:=(u+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j:Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let total:=(List.ofFn bill).sum
    let out:=R (cut+total)
    let exit:=phaseSpliceNewMode 15 (Fin.last (11*k))
    (∀ t<cut+total,(R t).state≠exit) ∧
    out.state=exit ∧ out.headA=Aj ∧ out.headB=Bp+Int.ofNat s ∧ out.tapeB=c.tapeB ∧
    (∀ j i,i<n → E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (readView (out.tapeA (Aj+Int.ofNat i))))) j=
      texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld gr (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center j-2*m+i)))) j) ∧
    (∀ z,stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (readView (out.tapeA z)))=
      stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (readView (c.tapeA z)))) ∧
    (∀ i<n,stationarySlotPayload (by decide : 0<2) (out.tapeA (Aj+Int.ofNat i))=(if i+1=n then 1 else 0)) ∧
    ∀ t≤cut+total,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro V readView R cut n bill total out exit
  exact texOriginalActualLateDirectNextEntryStages hp hd hh hr E kp gr F c entry Aj Bp Bc ALo B0 u m s L
    up mp sp atA atB arithHigh shortHigh arithChart shortLoB shortHiB shortChart center left right shortLo shortHi slotLo
    home headerLast bSpan homeCorridor homeChart header loChart hiChart slotGuide marked ownsA ownsB writeA slot arithLease
    shortLease homeLease readLease bLease

/-- Literal selected current A/B carrier specialization of stage.
This is a cardinal definitional equality, not an assertion that
old full controller factories agree. -/
def texActualR6SelectedLateStageTableMaterial {p a b k g r ar:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (E:Fin p≃TexOriginalLogicalRecord k g) (kp:0<k) (gr:0<r)
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) ar)
    (shortLoB shortHiB:Fin ar→Bool) (home headerLast:Fin (TexOriginalSharedFrameB p b)→Bool) :
    Table (15+(11*k+1)) (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b) :=
  texActualR6LateDirectStageTableMaterial (h:=TexActualDetectorDeepRawA a) hp hd hh hr E kp gr F shortLoB shortHiB
    (fun w=>rulerLowBit (unitRulerBits (texActualSelectedFirstStageShortRead ha hA w)))
    (fun w=>rulerHighBit (unitRulerBits (texActualSelectedFirstStageShortRead ha hA w)))
    (fun w=>rulerLowBit (unitRulerBits (texActualSelectedFirstStageNavRead hN hw ha hA w))) home headerLast

end TwoTapes.Physical.Preparation
