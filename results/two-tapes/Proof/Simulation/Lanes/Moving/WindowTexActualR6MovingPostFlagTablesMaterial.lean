module
public import WindowTexActualDetectorAllFitMeasured
public import WindowTexOriginalActualRetireSavedAndFlag
public import WindowTexActualR6MovingPostStaticBanksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact first six physical post rows of the original failure
route: saved-left seek+erase and actual first-nonemitted flag. -/
def texOriginalActualRetireSavedAndFlagTable {a b r : Nat} (hg : 0<r) (emitted : Bool) :
    Table 6 (2*a) (TexEpochRecordGuideSize r*b) :=
  let retire:=phaseSpliceTable (texOriginalActualSavedLeftSeekRows (a:=2*a) hg)
    (texOriginalActualSavedLeftRows (a:=2*a) hg false) (1:Fin 2) (0:Fin 2)
  phaseSpliceTable retire (texOriginalActualPostShiftFlagTable (a:=a) (b:=TexEpochRecordGuideSize r*b) emitted) (3:Fin 4) (0:Fin 2)

def texOriginalActualRetireSavedAndFlagStop : Fin 6 := 5
def texOriginalActualLastFlagStop : Fin 2 := 1

/-- The fail and true-last banks are actual fixed physical tables,
not an externally supplied outcome bit. The other post bank inputs
are separate exact pending physical constructors. -/
def texActualR6MovingPostBanksWithFlagsMaterial {k a b r : Nat} (hg : 0<r)
    (success : Table 49 (2*a) (TexEpochRecordGuideSize r*b))
    (countdown : Table 17 (2*a) (TexEpochRecordGuideSize r*b))
    (wall : Table 10 (2*a) (TexEpochRecordGuideSize r*b))
    (writeback : Table ((k+116)*(k-1+1)) (2*a) (TexEpochRecordGuideSize r*b))
    (decision : Table 20 (2*a) (TexEpochRecordGuideSize r*b))
    (failedReanchor : Table 6 (2*a) (TexEpochRecordGuideSize r*b))
    (lastHome : Table 2 (2*a) (TexEpochRecordGuideSize r*b)) :
    TexActualR6MovingPostBanksMaterial k (2*a) (TexEpochRecordGuideSize r*b) :=
  ⟨success,texOriginalActualRetireSavedAndFlagTable hg false,texOriginalActualPostShiftFlagTable false,
    countdown,wall,writeback,decision,failedReanchor,lastHome⟩

/-- On an actual failed physical detector, use its genuinely reached
raw image to retire the saved-left marker and author the independent
true first-nonemitted flag at Aj. The real base field chart yields
the retire inlet, not a separately supplied tested configuration.
The actual failure observation→energy gap remains a separate
native theorem on this same detector endpoint. -/
theorem texActualDetectorFailedAndRetiredSamePhysicalMaterial {p hRaw b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high : Fin ((2*TexOriginalDirectDonorA p hRaw))→Bool)
    (lowFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→low x=low y)
    (highFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→high x=high y)
    (Aj W : Int) (m : Nat) (used head : Fin k→Nat)
    (mp : 0<m) (usedCap : ∀ j,used j≤m) (headCap : ∀ j,head j≤6*m)
    (base : Configuration 90 ((2*TexOriginalDirectDonorA p hRaw)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (entry : base.state=0) (atA : base.headA=Aj) (atB : base.headB=W+Int.ofNat (6*m))
    (ruler : ∀ i<m,let w:=base.tapeA (Aj+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (saved : ∀ j i,i<m→(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) j).2=decide (i<used j))
    (wall : ∀ z,W+Int.ofNat (6*m)≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (wallChart : ∀ i≤6*m,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat i))=decide (i=0))
    (mark : ∀ j i,i≤6*m→(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (base.tapeB (W+Int.ofNat i))) j).2=decide (i=head j))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (Aj+Int.ofNat i) ∧ writesA (Aj+Int.ofNat i))
    (leaseB : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→ ownsB z)
    (grant : ∀ i≤6*m,writesB (W+Int.ofNat i))
    (failed : texOriginalActualFitPrefixFailed m used head k=true)
    (savedGrant : writesB (W+Int.ofNat (7*m+1))) :
    let F:=texActualDetectorAllFitTable hk hp hd hh hr hg D E low high
    let fitPaid:=texActualLaneClockMaterial (fun j : Fin k=>texOriginalActualFitLanePaid m (used j)) k
    let FRun:=run F (texActualFixedLanePrefixSeedMaterial base (k-1))
    let d:=FRun fitPaid
    let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch true) d
    let c:=phaseSpliceView (0:Fin 2) tested
    let P:=texOriginalActualRetireSavedAndFlagTable (a:=TexOriginalDirectDonorA p hRaw) hg false
    let postPaid:=m+4
    let y:=run P (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) postPaid
    d.state=texActualDetectorAllFitFailStop k ∧
    (∀ t<fitPaid,(FRun t).state≠texActualDetectorAllFitPassStop k∧(FRun t).state≠texActualDetectorAllFitFailStop k) ∧
    (∀ t≤fitPaid,ownsA (FRun t).headA∧ownsB (FRun t).headB) ∧ fitPaid≤k*(40*m) ∧
    TexOriginalMeasuredWriteBank P (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) postPaid y ownsA ownsB ∧
    y.state=texOriginalActualRetireSavedAndFlagStop ∧ y.headA=Aj ∧ y.headB=W+Int.ofNat (7*m+1) ∧
    texEpochRecordLeftRead hg (y.tapeB (W+Int.ofNat (7*m+1)))=false ∧
    stationarySlotPayload (by decide : 0<2) (y.tapeA Aj)=1 ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,z≠Aj→y.tapeA z=c.tapeA z) ∧
    (∀ z,z≠W+Int.ofNat (7*m+1)→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ l,texEpochLaneGuideRead D hg (y.tapeB z) l=texEpochLaneGuideRead D hg (c.tapeB z) l) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) := by
  intro F fitPaid FRun d tested c P postPaid y
  have detected:=texActualDetectorAllFitMeasured hk hp hd hh hr hg D E low high lowFactors highFactors Aj W m used head
    mp usedCap headCap base entry atA atB ruler savedLeft saved wall wallChart left mark ownsA ownsB writesA writesB leaseA leaseB grant
  have stop : d.state=texActualDetectorAllFitFailStop k := by
    have h:=detected.1
    change d.state=(if texOriginalActualFitPrefixFailed m used head k then texActualDetectorAllFitFailStop k else texActualDetectorAllFitPassStop k) at h
    rw [failed] at h
    exact h
  have chart : TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base k tested := by
    have h:=detected.2.2.2.2.2
    change TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base k
      (phaseSpliceView (texOriginalActualFitStickyLaunch (texOriginalActualFitPrefixFailed m used head k)) d) at h
    rw [failed] at h
    exact h
  have aPose : c.headA=Aj := chart.a
  have bPose : c.headB=W+Int.ofNat (6*m) := chart.b
  have guide (i : Nat) (hi : i≤m+1) :
      texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=m+1) := by
    have sameHead : c.headB=base.headB := bPose.trans atB.symm
    rw [sameHead]
    change texEpochRecordLeftRead hg (tested.tapeB (base.headB+Int.ofNat i))=_
    rw [chart.leftB]
    rw [atB]
    exact savedLeft i hi
  have aGrant : ownsA Aj∧writesA Aj := by
    have h:=leaseA 0 mp
    have rawZero : Aj+Int.ofNat 0=Aj := Int.add_zero _
    rw [rawZero] at h
    exact h
  have lease (i : Nat) (hi : i≤m+1) : ownsB (c.headB+Int.ofNat i) := by
    rw [bPose]
    have nn : (0:Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le _)
    have nn' : (0:Int)≤Int.ofNat (6*m) := Int.ofNat_le.mpr (Nat.zero_le _)
    have bound : Int.ofNat (6*m+i)≤Int.ofNat (8*m) := Int.ofNat_le.mpr (by omega)
    have rawAdd : Int.ofNat (6*m+i)=Int.ofNat (6*m)+Int.ofNat i := (Int.ofNat_add_ofNat (6*m) i).symm
    rw [rawAdd] at bound
    exact leaseB _ (by omega) (by omega)
  have retired:=texOriginalActualRetireSavedAndFlag D hg false c rfl Aj W m mp aPose bPose guide
    ownsA ownsB writesA writesB aGrant lease savedGrant
  refine ⟨stop,?_,detected.2.2.1,detected.2.2.2.1,?_⟩
  · intro t ht
    exact ⟨(detected.2.1 t ht).2,(detected.2.1 t ht).1⟩
  · exact retired

end TwoTapes.Physical.Preparation
