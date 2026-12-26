module
public import WindowTexActualFirstReturnParentHeaderMaterial
public import WindowTexActualFirstReturnEnteringCueHomeMaterial
public import WindowTexActualFirstReturnHalfRecordHomeMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Distinct actual parent destination bank with the genuine saved
entering-cue write. Original raw marks are copied into the existing
lane-guide plane before the returned tuples overwrite the marks.
The fresh cue itself drives the reverse to center. -/
def texActualFirstReturnParentDestinationCueTableMaterial {a b k r : Nat}
    (hk : 0<k) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (bp token last : Fin (TexEpochRecordGuideSize r*b)→Bool)
    (mark : Fin b→Fin k→Bool) (recordEnd : Fin b→Bool)
    (edge : Fin a→Fin 2) (low : Fin a→Bool) :
    Table (((3+2)+2)+4+(3+2)) a (TexEpochRecordGuideSize r*b) :=
  phaseSpliceTable
    (phaseSpliceTable (texActualFirstReturnParentHeaderTableMaterial bp token last)
      (texActualFirstReturnEnteringCueHomeTableMaterial hk D hg mark recordEnd)
      (phaseSpliceNewMode (3+2) 1) (phaseSpliceOldMode 2 (0:Fin 2)))
    (texActualFirstReturnHalfRecordHomeTableMaterial edge low)
    (phaseSpliceNewMode ((3+2)+2) (phaseSpliceNewMode 2 (1:Fin 2))) (phaseSpliceOldMode 2 (0:Fin 3))

theorem texActualFirstReturnParentDestinationCueMeasuredMaterial {a b k r : Nat}
    (hk : 0<k) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (bp token last : Fin (TexEpochRecordGuideSize r*b)→Bool)
    (mark : Fin b→Fin k→Bool) (recordEnd : Fin b→Bool)
    (edge : Fin a→Fin 2) (low : Fin a→Bool)
    (c : Configuration 3 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (Bp : Int) (s n center d : Nat) (positive : 0<s) (np : 0<n) (centerFit : center<n)
    (left : Bp≤c.headB-2) (headerRoom : Bp+Int.ofNat s≤c.headB) (radius : d≤center)
    (guide : ∀ z,Bp≤z→z≤c.headB-2→bp (c.tapeB z)=decide (z=Bp))
    (header : ∀ i<s,token (c.tapeB (Bp+Int.ofNat i))=true ∧ last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (endChart : ∀ i<n,recordEnd (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bp+Int.ofNat s+Int.ofNat i)))=decide (i+1=n))
    (markChart : ∀ i<n,∀ j,mark (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j=decide (i=center))
    (edgeChart : ∀ i≤2*d,edge (c.tapeA (c.headA+Int.ofNat i))=(if i=2*d then 1 else 0))
    (lowChart : ∀ i≤2*d,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int→Prop) (parkA : ownsA c.headA)
    (leaseHeader : ∀ z,Bp≤z→z≤c.headB → ownsB z)
    (leaseA : ∀ i≤2*d,ownsA (c.headA+Int.ofNat i))
    (leaseRecord : ∀ i<n,ownsB (Bp+Int.ofNat s+Int.ofNat i) ∧ writesB (Bp+Int.ofNat s+Int.ofNat i)) :
    let seekPaid:=(c.headB-2-Bp).toNat+1
    let paid:=((2+seekPaid+s)+(n+(n-center)))+((2*d+1)+(2*d+1))
    let T:=texActualFirstReturnParentDestinationCueTableMaterial hk D hg bp token last mark recordEnd edge low
    let seed:=phaseSpliceOldCfg (3+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let out:=run T seed paid
    TexOriginalMeasuredWriteBank T seed paid out ownsA ownsB ∧
    out.state=phaseSpliceNewMode (((3+2)+2)+4) (phaseSpliceNewMode 3 (1:Fin 2)) ∧
    out.headA=c.headA ∧ out.headB=Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d ∧ out.tapeA=c.tapeA ∧
    (∀ i<n,∀ j : Fin k,texEpochLaneGuideRead D hg (out.tapeB (Bp+Int.ofNat s+Int.ofNat i)) j.castSucc=decide (i=center)) ∧
    (∀ i<n,texEpochLaneGuideRead D hg (out.tapeB (Bp+Int.ofNat s+Int.ofNat i)) (Fin.last k)=false) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,¬writesB z → out.tapeB z=c.tapeB z) := by
  intro seekPaid paid T seed out
  let B:=TexEpochRecordGuideSize r*b
  let headerBank:=texActualFirstReturnParentHeaderTableMaterial (a:=a) bp token last
  let headerSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
  let headerOut : Configuration ((3+2)+2) a B:=⟨phaseSpliceNewMode (3+2) 1,c.tapeA,c.tapeB,c.headA,Bp+Int.ofNat s⟩
  let cueBank:=texActualFirstReturnEnteringCueHomeTableMaterial (a:=a) hk D hg mark recordEnd
  let cueLocal : Configuration 2 a B:=⟨0,c.tapeA,c.tapeB,c.headA,Bp+Int.ofNat s⟩
  let cueSeed:=phaseSpliceOldCfg 2 cueLocal
  let cueOut:=run cueBank cueSeed (n+(n-center))
  have measuredHeader :=texActualFirstReturnParentHeaderMeasuredMaterial bp token last c entry Bp s positive left headerRoom guide header
    ownsA ownsB parkA leaseHeader
  have hBank : TexOriginalMeasuredWriteBank headerBank headerSeed (2+seekPaid+s) headerOut ownsA ownsB :=
    ⟨measuredHeader.1,measuredHeader.2.1,measuredHeader.2.2⟩
  obtain ⟨cBank,cState,cA,cB,cTapeA,cCues,cExtra,cFields,cGrant⟩:=
    texActualFirstReturnEnteringCueHomeMeasuredMaterial hk D hg mark recordEnd cueLocal n center np centerFit rfl endChart markChart
      ownsA ownsB writesB parkA leaseRecord
  let hCue:=phaseSpliceTable headerBank cueBank headerOut.state (phaseSpliceOldMode 2 (0:Fin 2))
  let hCueOut:=phaseSpliceNewCfg ((3+2)+2) cueOut
  have first : TexOriginalMeasuredWriteBank hCue (phaseSpliceOldCfg 4 headerSeed) ((2+seekPaid+s)+(n+(n-center))) hCueOut ownsA ownsB :=
    texOriginalMeasuredWriteBankAppend headerBank cueBank headerSeed headerOut (phaseSpliceOldMode 2 (0:Fin 2)) cueOut
      (2+seekPaid+s) (n+(n-center)) (by omega) ownsA ownsB hBank cBank
  let halfBank:=texActualFirstReturnHalfRecordHomeTableMaterial (b:=B) edge low
  let afterCue : Configuration 3 a B:=⟨0,cueOut.tapeA,cueOut.tapeB,cueOut.headA,cueOut.headB⟩
  have halfEdge (i : Nat) (hi : i≤2*d) : edge (afterCue.tapeA (afterCue.headA+Int.ofNat i))=(if i=2*d then 1 else 0) := by
    change edge (cueOut.tapeA (cueOut.headA+Int.ofNat i))=_
    rw [show cueOut.tapeA=c.tapeA from cTapeA,show cueOut.headA=c.headA from cA]
    exact edgeChart i hi
  have halfLow (i : Nat) (hi : i≤2*d) : low (afterCue.tapeA (afterCue.headA+Int.ofNat i))=decide (i=0) := by
    change low (cueOut.tapeA (cueOut.headA+Int.ofNat i))=_
    rw [show cueOut.tapeA=c.tapeA from cTapeA,show cueOut.headA=c.headA from cA]
    exact lowChart i hi
  have halfLeaseA (i : Nat) (hi : i≤2*d) : ownsA (afterCue.headA+Int.ofNat i) := by
    change ownsA (cueOut.headA+Int.ofNat i)
    rw [show cueOut.headA=c.headA from cA]
    exact leaseA i hi
  have halfLeaseB (i : Nat) (hi : i≤d) : ownsB (afterCue.headB-Int.ofNat i) := by
    have cap : i≤center := hi.trans radius
    have eq : afterCue.headB-Int.ofNat i=Bp+Int.ofNat s+Int.ofNat (center-i) := by
      change cueOut.headB-Int.ofNat i=_
      rw [show cueOut.headB=Bp+Int.ofNat s+Int.ofNat center from cB]
      simp only [Int.ofNat_eq_natCast]
      rw [Int.natCast_sub cap]
      omega
    rw [eq]
    exact (leaseRecord _ ((Nat.sub_le _ _).trans_lt centerFit)).1
  have half:=texActualFirstReturnHalfRecordHomeMeasuredMaterial edge low afterCue rfl d halfEdge halfLow ownsA ownsB halfLeaseA halfLeaseB
  let finish : Configuration (3+2) a B:=⟨phaseSpliceNewMode 3 1,cueOut.tapeA,cueOut.tapeB,cueOut.headA,cueOut.headB-Int.ofNat d⟩
  have halfMeasured : TexOriginalMeasuredWriteBank halfBank (phaseSpliceView (phaseSpliceOldMode 2 (0:Fin 3)) hCueOut)
      ((2*d+1)+(2*d+1)) finish ownsA ownsB :=
    ⟨half.1,half.2.1,half.2.2⟩
  have joined:=texOriginalMeasuredWriteBankAppend hCue halfBank (phaseSpliceOldCfg 4 headerSeed) hCueOut
    (phaseSpliceOldMode 2 (0:Fin 3)) finish ((2+seekPaid+s)+(n+(n-center))) ((2*d+1)+(2*d+1))
    (by omega) ownsA ownsB first halfMeasured
  have mode : hCueOut.state=phaseSpliceNewMode ((3+2)+2) (phaseSpliceNewMode 2 (1:Fin 2)) :=
    congrArg (phaseSpliceNewMode ((3+2)+2)) cState
  have joint : TexOriginalMeasuredWriteBank T seed paid (phaseSpliceNewCfg (((3+2)+2)+4) finish) ownsA ownsB := by
    rw [mode] at joined
    have tableEq : T=phaseSpliceTable hCue halfBank (phaseSpliceNewMode ((3+2)+2) (phaseSpliceNewMode 2 (1:Fin 2))) (phaseSpliceOldMode 2 (0:Fin 3)) := rfl
    have seedEq : seed=phaseSpliceOldCfg (3+2) (phaseSpliceOldCfg 4 headerSeed) := rfl
    rw [tableEq,seedEq]
    exact joined
  have endpoint : out=phaseSpliceNewCfg (((3+2)+2)+4) finish := joint.atStop
  refine ⟨endpoint.symm ▸ joint,congrArg Configuration.state endpoint,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [endpoint]
    exact cA
  · rw [endpoint]
    change cueOut.headB-Int.ofNat d=_
    rw [show cueOut.headB=Bp+Int.ofNat s+Int.ofNat center from cB]
  · rw [endpoint]
    exact cTapeA
  · intro i hi j
    rw [endpoint]
    exact cCues i hi j
  · intro i hi
    rw [endpoint]
    exact cExtra i hi
  · intro z
    rw [endpoint]
    exact cFields z
  · intro z no
    rw [endpoint]
    exact cGrant z no

end TwoTapes.Physical.Preparation
