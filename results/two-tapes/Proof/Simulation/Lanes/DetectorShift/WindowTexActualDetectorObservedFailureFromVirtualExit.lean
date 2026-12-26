module
public import WindowTexActualDetectorAllFitMeasured
public import WindowTexActualSignedFitExitMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual record word read by the physical fit scanner.  These
are its literal existing B-layer field projections, not an alternate
logical alphabet or assumed head index. -/
def texActualDetectorWordData {p b k g r : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g)
    (w : Fin (TexEpochRecordGuideSize r*TexActualDetectorRawB p b)) (j : Fin k) : Fin g :=
  (texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).1

def texActualDetectorWordMark {p b k g r : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g)
    (w : Fin (TexEpochRecordGuideSize r*TexActualDetectorRawB p b)) (j : Fin k) : Bool :=
  (texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).2

/-- The genuinely reached physical all-lane fixed-table terminal
is a failure exactly when the actual virtual child has a head
outside the next predicted radius.  The restored W chart is
a premise about the actual reached tapes; no earlier or later
control bit, arbitrary head list or failure witness is supplied.
Viewing the same tape configuration at a child-control state
below merely aligns the typed observation, with no paid tick. -/
theorem texActualDetectorObservedFailureFromVirtualExit {q p hRaw b k g r : Nat}
    (hk : 0<k) (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high : Fin (2*TexOriginalDirectDonorA p hRaw)→Bool)
    (lowFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y → low x=low y)
    (highFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y → high x=high y)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (Aj W D0 : Int) (m cursor : Nat) (center : Fin k→Int) (reverse : Fin k→Bool) (used : Fin k→Nat)
    (mp : 0<m) (usedCap : ∀ j,used j≤m)
    (child finish : Configuration q (2*TexOriginalDirectDonorA p hRaw) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (vEntry vOut : TexActualVirtualRecordMaterial k g)
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (exit : TexActualVirtualExitMaterial source m cursor D0
      (texActualDetectorWordData hp hd hh hr hg E) (texActualDetectorWordMark hp hd hh hr hg E)
      child finish vEntry vOut rows)
    (oldFit : ∀ j,center j-Int.ofNat m≤vEntry.head j ∧ vEntry.head j≤center j+Int.ofNat m)
    (base : Configuration 90 (2*TexOriginalDirectDonorA p hRaw) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (chart : TexActualSignedWindowChartMaterial W m center reverse
      (texActualDetectorWordData hp hd hh hr hg E) (texActualDetectorWordMark hp hd hh hr hg E)
      (phaseSpliceView child.state base) vOut)
    (entry : base.state=0) (atA : base.headA=Aj) (atB : base.headB=W+Int.ofNat (6*m))
    (ruler : ∀ i<m,let w:=base.tapeA (Aj+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (saved : ∀ j i,i<m → texActualDetectorWordMark hp hd hh hr hg E
      (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i)) j=decide (i<used j))
    (wall : ∀ z,W+Int.ofNat (6*m)≤z → z≤W+Int.ofNat (8*m) → texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (wallChart : ∀ i≤6*m,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (Aj+Int.ofNat i)∧writesA (Aj+Int.ofNat i))
    (leaseB : ∀ z,W≤z → z≤W+Int.ofNat (8*m) → ownsB z)
    (grant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let T:=texActualDetectorAllFitTable hk hp hd hh hr hg D E low high
    let paid:=texActualLaneClockMaterial (fun l : Fin k=>texOriginalActualFitLanePaid m (used l)) k
    let R:=run T (texActualFixedLanePrefixSeedMaterial base (k-1))
    let y:=R paid
    (y.state=texActualDetectorAllFitFailStop k ↔
      ∃ j : Fin k,¬(texActualSignedShiftedCenterMaterial center reverse used j-Int.ofNat m≤vOut.head j ∧
        vOut.head j≤texActualSignedShiftedCenterMaterial center reverse used j+Int.ofNat m)) ∧
    (∀ t<paid,(R t).state≠texActualDetectorAllFitFailStop k∧(R t).state≠texActualDetectorAllFitPassStop k) ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ paid≤k*(40*m) := by
  intro T paid R y
  obtain ⟨head,headCap,mark,meaning⟩ := texActualSignedFitIndicesOfExitMaterial
    source m cursor D0 W center reverse used
    (texActualDetectorWordData hp hd hh hr hg E) (texActualDetectorWordMark hp hd hh hr hg E)
    child finish (phaseSpliceView child.state base) vEntry vOut rows exit oldFit chart
  obtain ⟨mode,early,visits,cap,allBad,_⟩:=texActualDetectorAllFitMeasured hk hp hd hh hr hg D E
    low high lowFactors highFactors Aj W m used head mp usedCap headCap base entry atA atB ruler savedLeft saved
      wall wallChart left mark ownsA ownsB writesA writesB leaseA leaseB grant
  let failed := texOriginalActualFitPrefixFailed m used head k
  have modeActual : y.state=(if failed then texActualDetectorAllFitFailStop k else texActualDetectorAllFitPassStop k) := mode
  have distinct : texActualDetectorAllFitFailStop k≠texActualDetectorAllFitPassStop k := by
    intro equal
    have values := congrArg Fin.val equal
    change 90*(k-1)+88=90*(k-1)+89 at values
    omega
  have observed : y.state=texActualDetectorAllFitFailStop k ↔ failed=true := by
    constructor
    · intro hit
      by_cases yes : failed=true
      · exact yes
      · rw [ite_eq_right yes] at modeActual
        exact False.elim (distinct (hit.symm.trans modeActual))
    · intro yes
      rw [ite_eq_left yes] at modeActual
      exact modeActual
  refine ⟨?_,early,visits,cap⟩
  rw [observed]
  change texOriginalActualFitPrefixFailed m used head k=true ↔ _
  rw [allBad]
  constructor
  · rintro ⟨j,bad⟩
    exact ⟨j,fun fit=>bad ((meaning j).mpr fit)⟩
  · rintro ⟨j,bad⟩
    exact ⟨j,fun fit=>bad ((meaning j).mp fit)⟩

end TwoTapes.Physical.Preparation
