module
public import WindowTexOriginalActualFitBoundaryPaid
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalActualFitReadOnlyIsMeasured {n a b : Nat}
    (T : Table n a b) (c : Configuration n a b) (paid : Nat) (stop : Fin n) (A B : Int) (ownsA ownsB : Int→Prop)
    (h : ReadOnlyBankRun T c paid stop A B ownsA ownsB) :
    TexOriginalMeasuredWriteBank T c paid ⟨stop,c.tapeA,c.tapeB,A,B⟩ ownsA ownsB :=
  ⟨h.1,h.2.1,h.2.2⟩

/-- From the actual W-left and a genuinely recovered saved prefix,
author the low test endpoint after two short ruler pairs plus the
prefix advance, then the high endpoint after two more pairs. Both
marks are in the same selected comparison guide. Its old interval
has already been cleared by the measured selected-guide clear.
Only these two physical B words change; A stays at its true slot
low, and the true logical head mark is not a comparison marker. -/
theorem texOriginalActualAuthorsWindowFitBoundaries {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (valid low high : Fin a→Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (m used : Nat) (mp : 0<m) (fit : used≤m)
    (chart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      valid w=decide (i<used) ∧ high w=decide (i+1=m) ∧ low w=decide (i=0))
    (cleared : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (c.headB+Int.ofNat i)) lane.castSucc=false)
    (ownsA ownsB writesB : Int→Prop) (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤6*m,ownsB (c.headB+Int.ofNat i))
    (writeLow : writesB (c.headB+Int.ofNat (2*m+used)))
    (writeHigh : writesB (c.headB+Int.ofNat (4*m+used))) :
    let pair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*b) low high .right .stay true false
    let two := phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4)
    let prefixBank := phaseSpliceTable (texOriginalWindowFitPrefixWalkRows (b:=TexEpochRecordGuideSize r*b) valid high)
      (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) low .left .stay false) (1:Fin 2) (0:Fin 2)
    let stamp := texOriginalActualFitBoundaryRows (a:=a) D hg lane
    let travelLow := phaseSpliceTable two prefixBank (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin 4)
    let lower := phaseSpliceTable travelLow stamp (phaseSpliceNewMode 8 (phaseSpliceNewMode 2 (1:Fin 2))) (0:Fin 2)
    let travelHigh := phaseSpliceTable lower two (phaseSpliceNewMode 12 (1:Fin 2)) (0:Fin 8)
    let T := phaseSpliceTable travelHigh stamp (phaseSpliceNewMode 14 (phaseSpliceNewMode 4 (3:Fin 4))) (0:Fin 2)
    let seed := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 8 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4
      (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)))))
    let paid := (m+m+(m+m))+(m+m)+1+(m+m+(m+m))+1
    let R := run T seed
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 22 (1:Fin 2)) ∧ y.state=phaseSpliceNewMode 22 (1:Fin 2) ∧
    y.headA=c.headA ∧ y.headB=c.headB+Int.ofNat (4*m+used) ∧ y.tapeA=c.tapeA ∧
    (∀ i≤6*m,texEpochLaneGuideRead D hg (y.tapeB (c.headB+Int.ofNat i)) lane.castSucc=
      decide (i=2*m+used∨i=4*m+used)) ∧
    (∀ z,z≠c.headB+Int.ofNat (2*m+used)→z≠c.headB+Int.ofNat (4*m+used)→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro pair two prefixBank stamp travelLow lower travelHigh T seed paid R y
  let d := m+m+(m+m)
  let f := m+m
  let L := c.headB+Int.ofNat (2*m+used)
  let H := c.headB+Int.ofNat (4*m+used)
  have nav (i : Nat) (hi : i<m) : low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m) := ⟨(chart i hi).2.2,(chart i hi).2.1⟩
  have park : ownsA c.headA := by simpa using leaseA 0 mp
  have first := texOriginalActualFitTwoShortPairs low high c entry m mp nav ownsA ownsB leaseA
    (fun i hi=>leaseB i (by omega))
  let x : Configuration 2 a (TexEpochRecordGuideSize r*b) := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (2*m)⟩
  have prefixWalk := texOriginalActualWindowFitPrefixWalk valid high low x rfl m used mp fit chart ownsA ownsB leaseA
    (fun i hi=>by
      change ownsB (c.headB+Int.ofNat (2*m)+Int.ofNat i)
      have pose : c.headB+Int.ofNat (2*m)+Int.ofNat i=c.headB+Int.ofNat (2*m+i) := by
        change c.headB+((2*m:Nat):Int)+(i:Int)=c.headB+((2*m+i:Nat):Int)
        omega
      rw [pose]
      exact leaseB _ (by omega))
  have poseLow : c.headB+Int.ofNat (2*m)+Int.ofNat used=L := by
    change c.headB+((2*m:Nat):Int)+(used:Int)=c.headB+((2*m+used:Nat):Int)
    omega
  rw [poseLow] at prefixWalk
  let startTwo := phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)
  have lowRead := readOnlyBankAppend two prefixBank startTwo d f (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin 4)
    (phaseSpliceNewMode 2 (1:Fin 2)) c.headA (c.headB+Int.ofNat (2*m)) c.headA L ownsA ownsB first prefixWalk (by dsimp [f]; omega)
  let lowOut : Configuration 12 a (TexEpochRecordGuideSize r*b) :=
    ⟨phaseSpliceNewMode 8 (phaseSpliceNewMode 2 (1:Fin 2)),c.tapeA,c.tapeB,c.headA,L⟩
  have measuredLow : TexOriginalMeasuredWriteBank travelLow (phaseSpliceOldCfg 4 startTwo) (d+f) lowOut ownsA ownsB :=
    ⟨lowRead.1,lowRead.2.1,lowRead.2.2⟩
  let lowSeed := phaseSpliceView (0:Fin 2) lowOut
  obtain ⟨lowStamp,lowMode,lowA,lowB,lowTape,lowBit,lowOutside,lowOther,lowLeft,lowRaw,_⟩ :=
    texOriginalActualFitBoundaryPaid D hg lane lowSeed rfl ownsA ownsB writesB park (leaseB (2*m+used) (by omega)) writeLow
  let lowMark := run stamp lowSeed 1
  have lowPaid := texOriginalMeasuredWriteBankAppend travelLow stamp (phaseSpliceOldCfg 4 startTwo) lowOut
    (0:Fin 2) lowMark (d+f) 1 (by decide) ownsA ownsB measuredLow lowStamp
  let next := phaseSpliceView (0:Fin 2) lowMark
  have nextA : next.headA=c.headA := lowA
  have nextB : next.headB=L := lowB
  have nextTape : next.tapeA=c.tapeA := lowTape
  have navNow (i : Nat) (hi : i<m) : low (next.tapeA (next.headA+Int.ofNat i))=decide (i=0) ∧
      high (next.tapeA (next.headA+Int.ofNat i))=decide (i+1=m) := by rw [nextTape,nextA]; exact nav i hi
  have nextLeaseA (i : Nat) (hi : i<m) : ownsA (next.headA+Int.ofNat i) := by rw [nextA]; exact leaseA i hi
  have nextLeaseB (i : Nat) (hi : i≤2*m) : ownsB (next.headB+Int.ofNat i) := by
    rw [nextB]
    change ownsB (c.headB+Int.ofNat (2*m+used)+Int.ofNat i)
    have pose : c.headB+Int.ofNat (2*m+used)+Int.ofNat i=c.headB+Int.ofNat (2*m+used+i) := by
      change c.headB+((2*m+used:Nat):Int)+(i:Int)=c.headB+((2*m+used+i:Nat):Int)
      omega
    rw [pose]
    exact leaseB _ (by omega)
  have highRead := texOriginalActualFitTwoShortPairs low high next rfl m mp navNow ownsA ownsB nextLeaseA nextLeaseB
  have poseHigh : next.headB+Int.ofNat (2*m)=H := by
    rw [nextB]
    change c.headB+((2*m+used:Nat):Int)+((2*m:Nat):Int)=c.headB+((4*m+used:Nat):Int)
    omega
  rw [nextA,poseHigh] at highRead
  let highOut : Configuration 8 a (TexEpochRecordGuideSize r*b) :=
    ⟨phaseSpliceNewMode 4 (3:Fin 4),next.tapeA,next.tapeB,c.headA,H⟩
  have highMeasured : TexOriginalMeasuredWriteBank two (phaseSpliceView (0:Fin 8) (phaseSpliceNewCfg 12 lowMark)) d highOut ownsA ownsB :=
    ⟨highRead.1,highRead.2.1,highRead.2.2⟩
  have highPaid := texOriginalMeasuredWriteBankAppend lower two (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 startTwo))
    (phaseSpliceNewCfg 12 lowMark) (0:Fin 8) highOut (d+f+1) d (by dsimp [d]; omega)
    ownsA ownsB lowPaid highMeasured
  have lowFinalMode : (phaseSpliceNewCfg 12 lowMark).state=phaseSpliceNewMode 12 (1:Fin 2) :=
    congrArg (phaseSpliceNewMode 12) lowMode
  rw [lowFinalMode] at highPaid
  let hiSeed := phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 14 highOut)
  obtain ⟨hiStamp,hiMode,hiA,hiB,hiTape,hiBit,hiOutside,hiOther,hiLeft,hiRaw,_⟩ :=
    texOriginalActualFitBoundaryPaid D hg lane hiSeed rfl ownsA ownsB writesB park (leaseB (4*m+used) (by omega)) writeHigh
  let hiMark := run stamp hiSeed 1
  have full := texOriginalMeasuredWriteBankAppend travelHigh stamp
    (phaseSpliceOldCfg 8 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 startTwo))) (phaseSpliceNewCfg 14 highOut)
    (0:Fin 2) hiMark (d+f+1+d) 1 (by decide) ownsA ownsB highPaid hiStamp
  have endExact : y=phaseSpliceNewCfg 22 hiMark := full.atStop
  have rawHigh (z : Int) (hz : z≠H) : hiMark.tapeB z=lowMark.tapeB z := hiOutside z hz
  have rawLow (z : Int) (hz : z≠L) : lowMark.tapeB z=c.tapeB z := lowOutside z hz
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,full.visits⟩
  · have h := full.first
    rw [show (phaseSpliceNewCfg 22 hiMark).state=phaseSpliceNewMode 22 (1:Fin 2) from congrArg (phaseSpliceNewMode 22) hiMode] at h
    exact h
  · rw [endExact]; exact congrArg (phaseSpliceNewMode 22) hiMode
  · rw [endExact]; exact hiA
  · rw [endExact]; exact hiB
  · rw [endExact]; exact hiTape.trans nextTape
  · intro i hiI
    rw [endExact]
    let z := c.headB+Int.ofNat i
    change texEpochLaneGuideRead D hg (hiMark.tapeB z) lane.castSucc=_
    by_cases atHigh : i=4*m+used
    · have yes : decide (i=2*m+used∨i=4*m+used)=true := decide_eq_true_eq.mpr (Or.inr atHigh)
      have zH : z=H := by
        change c.headB+(i:Int)=c.headB+((4*m+used:Nat):Int)
        rw [atHigh]
      rw [yes,zH]
      exact hiBit
    · have notHigh : z≠H := by dsimp [z,H]; omega
      rw [rawHigh z notHigh]
      by_cases atLow : i=2*m+used
      · have yes : decide (i=2*m+used∨i=4*m+used)=true := decide_eq_true_eq.mpr (Or.inl atLow)
        have zL : z=L := by
          change c.headB+(i:Int)=c.headB+((2*m+used:Nat):Int)
          rw [atLow]
        rw [yes,zL]
        exact lowBit
      · have notLow : z≠L := by dsimp [z,L]; omega
        rw [rawLow z notLow,cleared i hiI,decide_eq_false (by omega)]
  · intro z loZ hiZ
    rw [endExact]
    exact (rawHigh z hiZ).trans (rawLow z loZ)
  · intro z j hj
    rw [endExact]
    exact (hiOther z j hj).trans (lowOther z j hj)
  · intro z
    rw [endExact]
    exact (hiLeft z).trans (lowLeft z)
  · intro z
    rw [endExact]
    exact (hiRaw z).trans (lowRaw z)

end TwoTapes.Physical.Preparation
