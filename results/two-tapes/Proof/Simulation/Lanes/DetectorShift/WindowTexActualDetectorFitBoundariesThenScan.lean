module
public import WindowTexOriginalActualFitScanLiteral
public import WindowTexActualDetectorFitRestoresSavedAndClearsWindow
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real W-left to authored comparison endpoints, paid reverse
to the true W-left, then the complete 6m+1 physical head scan.
Both marked endpoints are inclusive. The current logical tuple
and real head mark are not changed by the test. -/
theorem texActualDetectorFitBoundariesThenScan {p hRaw b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (low high : Fin ((2*TexOriginalDirectDonorA p hRaw))→Bool)
    (c : Configuration 2 ((2*TexOriginalDirectDonorA p hRaw)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (entry : c.state=0) (W : Int) (m used h : Nat) (mp : 0<m) (fit : used≤m) (hBound : h≤6*m)
    (atLeft : c.headB=W)
    (prefixChart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used) ∧ high w=decide (i+1=m) ∧ low w=decide (i=0))
    (cleared : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) lane.castSucc=false)
    (wall : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat i))=decide (i=0))
    (mark : ∀ i≤6*m,(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (c.tapeB (W+Int.ofNat i))) lane).2=decide (i=h))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤6*m,ownsB (W+Int.ofNat i))
    (grant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let valid:=fun w=>(texEpochIncomingSlotDatum hp E w lane).2
    let pair:=signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) low high .right .stay true false
    let two:=phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4)
    let prefixBank:=phaseSpliceTable (texOriginalWindowFitPrefixWalkRows (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) valid high)
      (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) low .left .stay false) (1:Fin 2) (0:Fin 2)
    let stamp:=texOriginalActualFitBoundaryRows (a:=(2*TexOriginalDirectDonorA p hRaw)) D hg lane
    let travelLow:=phaseSpliceTable two prefixBank (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin 4)
    let lower:=phaseSpliceTable travelLow stamp (phaseSpliceNewMode 8 (phaseSpliceNewMode 2 (1:Fin 2))) (0:Fin 2)
    let travelHigh:=phaseSpliceTable lower two (phaseSpliceNewMode 12 (1:Fin 2)) (0:Fin 8)
    let author:=phaseSpliceTable travelHigh stamp (phaseSpliceNewMode 14 (phaseSpliceNewMode 4 (3:Fin 4))) (0:Fin 2)
    let rewind:=taggedSeekTable .b .reverse (fun _ : Fin ((2*TexOriginalDirectDonorA p hRaw))=>false) (texEpochRecordLeftRead hg)
    let first:=phaseSpliceTable author rewind (phaseSpliceNewMode 22 (1:Fin 2)) (0:Fin 2)
    let endpoint:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let logicalHead:=fun w=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane).2
    let wallRead:=fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let scan:=texOriginalActualFitLiteralRows (a:=(2*TexOriginalDirectDonorA p hRaw)) endpoint logicalHead wallRead
    let T:=phaseSpliceTable first scan (phaseSpliceNewMode 24 (1:Fin 2)) (0:Fin 8)
    let authorSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 8 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)))))
    let authorPaid:=(m+m+(m+m))+(m+m)+1+(m+m+(m+m))+1
    let rewindPaid:=4*m+used+1
    let paid:=authorPaid+rewindPaid+(6*m+1)
    let R:=run T (phaseSpliceOldCfg 8 (phaseSpliceOldCfg 2 authorSeed))
    let y:=R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 26 (6:Fin 8) ∧ (R t).state≠phaseSpliceNewMode 26 (7:Fin 8)) ∧
    y.state=phaseSpliceNewMode 26 (if 2*m+used≤h∧h≤4*m+used then 7 else 6:Fin 8) ∧
    y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧ y.tapeA=c.tapeA ∧
    (∀ i≤6*m,endpoint (y.tapeB (W+Int.ofNat i))=decide (i=2*m+used∨i=4*m+used)) ∧
    (∀ z,z≠W+Int.ofNat (2*m+used)→z≠W+Int.ofNat (4*m+used)→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro valid pair two prefixBank stamp travelLow lower travelHigh author rewind first endpoint logicalHead wallRead scan T authorSeed authorPaid rewindPaid paid R y
  obtain ⟨authEarly,authMode,authA,authB,authTape,authMarks,authOff,authOther,authLeft,authRaw,authVisits⟩ :=
    texOriginalActualAuthorsWindowFitBoundaries D hg lane valid low high c entry m used mp fit prefixChart
      (fun i hi=>by rw [atLeft]; exact cleared i hi) ownsA ownsB writesB leaseA
      (fun i hi=>by rw [atLeft]; exact leaseB i hi) (by rw [atLeft]; exact grant _ (by omega)) (by rw [atLeft]; exact grant _ (by omega))
  let authStop:=run author authorSeed authorPaid
  have authorMeasured : TexOriginalMeasuredWriteBank author authorSeed authorPaid authStop ownsA ownsB := by
    refine ⟨?_,rfl,authVisits⟩
    rw [show authStop.state=phaseSpliceNewMode 22 (1:Fin 2) from authMode]; exact authEarly
  let x:=phaseSpliceView (0:Fin 2) authStop
  have xB : x.headB=W+Int.ofNat (4*m+used) := authB.trans (congrArg (fun z=>z+Int.ofNat (4*m+used)) atLeft)
  have xA : x.headA=c.headA := authA
  have xTape : x.tapeA=c.tapeA := authTape
  have reachable : W≤x.headB := by rw [xB]; have nn : 0 ≤ Int.ofNat (4*m+used) := Int.natCast_nonneg _; omega
  have leftNow (z : Int) (lo : W≤z) (hi : z≤x.headB) : texEpochRecordLeftRead hg (x.tapeB z)=decide (z=W) := by
    let i:=(z-W).toNat
    have cast : Int.ofNat i=z-W := Int.toNat_of_nonneg (by omega)
    have ib : i≤6*m := by
      rw [xB] at hi
      change (i : Int)=z-W at cast
      change z≤W+((4*m+used : Nat) : Int) at hi
      omega
    have pose : z=W+Int.ofNat i := by omega
    rw [pose,show texEpochRecordLeftRead hg (x.tapeB (W+Int.ofNat i))=
      texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat i)) from authLeft _,left i ib]
    exact decide_eq_decide.mpr (by omega)
  have rewindLease (z : Int) (lo : W≤z) (hi : z≤x.headB) : ownsB z := by
    let i:=(z-W).toNat
    have cast : Int.ofNat i=z-W := Int.toNat_of_nonneg (by omega)
    have ib : i≤6*m := by
      rw [xB] at hi
      change (i : Int)=z-W at cast
      change z≤W+((4*m+used : Nat) : Int) at hi
      omega
    rw [show z=W+Int.ofNat i by omega]
    exact leaseB i ib
  have rewindRun:=texActualDetectorParkedBReverse (texEpochRecordLeftRead hg) x rfl W reachable leftNow ownsA ownsB
    (by rw [xA]; simpa using leaseA 0 mp) rewindLease
  have clock : (x.headB-W).toNat+1=rewindPaid := by
    rw [xB]
    have hsub : W+Int.ofNat (4*m+used)-W=Int.ofNat (4*m+used) := by omega
    rw [hsub]
    change (Int.ofNat (4*m+used)).toNat+1=4*m+used+1
    rfl
  rw [clock,xA] at rewindRun
  let rewindStop : Configuration 2 ((2*TexOriginalDirectDonorA p hRaw)) _ :=⟨1,c.tapeA,authStop.tapeB,c.headA,W⟩
  have measured : TexOriginalMeasuredWriteBank rewind x rewindPaid rewindStop ownsA ownsB := by
    refine ⟨rewindRun.1,?_,rewindRun.2.2⟩
    rw [rewindRun.2.1,xTape]
    rfl
  have joined:=texOriginalMeasuredWriteBankAppend author rewind authorSeed authStop (0:Fin 2) rewindStop authorPaid rewindPaid
    (by dsimp [rewindPaid]; omega) ownsA ownsB authorMeasured measured
  rw [show authStop.state=phaseSpliceNewMode 22 (1:Fin 2) from authMode] at joined
  let z:=phaseSpliceView (0:Fin 8) rewindStop
  have boundNow (i : Nat) (hi : i≤6*m) : endpoint (z.tapeB (z.headB+Int.ofNat i))=decide (i=2*m+used∨i=4*m+used) := by
    change endpoint (authStop.tapeB (W+Int.ofNat i))=_
    rw [←atLeft]; exact authMarks i hi
  have markNow (i : Nat) (hi : i≤6*m) : logicalHead (z.tapeB (z.headB+Int.ofNat i))=decide (i=h) := by
    change logicalHead (authStop.tapeB (W+Int.ofNat i))=_
    unfold logicalHead
    rw [authRaw]; exact mark i hi
  have wallNow (i : Nat) (hi : i≤6*m) : wallRead (z.tapeB (z.headB+Int.ofNat i))=decide (i=6*m) := by
    have diff : (Fin.last k : Fin (k+1))≠lane.castSucc := by intro eq; have v:=congrArg Fin.val eq; have l:=lane.isLt; change k=lane.val at v; omega
    change texEpochLaneGuideRead D hg (authStop.tapeB (W+Int.ofNat i)) (Fin.last k)=_
    exact (authOther _ _ diff).trans (wall i hi)
  have scanRun:=texOriginalActualFitLiteralScan endpoint logicalHead wallRead z rfl m used h mp fit hBound
    boundNow markNow wallNow ownsA ownsB
    (by change ownsA c.headA; simpa using leaseA 0 mp)
    (fun i hi=>by change ownsB (W+Int.ofNat i); exact leaseB i hi)
  obtain ⟨scanEarly,scanState,scanA,scanB,scanTA,scanTB,scanVisits⟩:=scanRun
  let scanStop:=run scan z (6*m+1)
  have scanMeasured : TexOriginalMeasuredWriteBank scan z (6*m+1) scanStop ownsA ownsB := by
    refine ⟨?_,rfl,scanVisits⟩
    rw [show scanStop.state=(if 2*m+used≤h∧h≤4*m+used then 7 else 6) from scanState]
    intro t ht eq
    have early : (run scan z t).state.val<6 := scanEarly t ht
    by_cases hf : 2*m+used≤h∧h≤4*m+used
    · have vv : (run scan z t).state=(7:Fin 8) := by simpa [hf] using eq
      have valEq : (run scan z t).state.val=7 := congrArg Fin.val vv
      omega
    · have vv : (run scan z t).state=(6:Fin 8) := by simpa [hf] using eq
      have valEq : (run scan z t).state.val=6 := congrArg Fin.val vv
      omega
  have full:=texOriginalMeasuredWriteBankAppend first scan (phaseSpliceOldCfg 2 authorSeed) (phaseSpliceNewCfg 24 rewindStop)
    (0:Fin 8) scanStop (authorPaid+rewindPaid) (6*m+1) (Nat.succ_pos _) ownsA ownsB joined scanMeasured
  have endExact : y=phaseSpliceNewCfg 26 scanStop := full.atStop
  obtain ⟨pre,post⟩:=runPhaseSpliceAtFirst first scan (phaseSpliceNewMode 24 (1:Fin 2)) (0:Fin 8) (phaseSpliceOldCfg 2 authorSeed)
    (authorPaid+rewindPaid) (congrArg Configuration.state joined.atStop) joined.first
  have stopTape : scanStop.tapeB=authStop.tapeB := scanTB
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,full.visits⟩
  · intro t ht
    by_cases before:t≤authorPaid+rewindPaid
    · have preR : R t=phaseSpliceOldCfg 8 (run first (phaseSpliceOldCfg 2 authorSeed) t) := pre t before
      rw [preR]
      have small : (run first (phaseSpliceOldCfg 2 authorSeed) t).state.val<26 :=
        (run first (phaseSpliceOldCfg 2 authorSeed) t).state.isLt
      constructor
      · intro eq
        have v : (run first (phaseSpliceOldCfg 2 authorSeed) t).state.val=32 := congrArg Fin.val eq
        omega
      · intro eq
        have v : (run first (phaseSpliceOldCfg 2 authorSeed) t).state.val=33 := congrArg Fin.val eq
        omega
    · let i:=t-(authorPaid+rewindPaid)
      have time:t=authorPaid+rewindPaid+(i-1+1) := by dsimp [i]; omega
      have il:i<6*m+1 := by dsimp [i,paid] at *; omega
      have postR : R (authorPaid+rewindPaid+(i-1+1))=
        phaseSpliceNewCfg 26 (run scan (phaseSpliceView (0:Fin 8)
          (run first (phaseSpliceOldCfg 2 authorSeed) (authorPaid+rewindPaid))) (i-1+1)) := post (i-1)
      rw [time,postR,joined.atStop,show i-1+1=i by dsimp [i]; omega]
      change (phaseSpliceNewCfg 26 (run scan z i)).state≠phaseSpliceNewMode 26 (6:Fin 8) ∧
        (phaseSpliceNewCfg 26 (run scan z i)).state≠phaseSpliceNewMode 26 (7:Fin 8)
      have small : (run scan z i).state.val<6 := scanEarly i il
      constructor
      · intro eq
        have v : 26+(run scan z i).state.val=32 := congrArg Fin.val eq
        omega
      · intro eq
        have v : 26+(run scan z i).state.val=33 := congrArg Fin.val eq
        omega
  · rw [endExact]; exact congrArg (phaseSpliceNewMode 26) scanState
  · rw [endExact]; exact scanA
  · rw [endExact]; exact scanB
  · rw [endExact]; exact scanTA
  · intro i hi
    rw [endExact]
    change endpoint (scanStop.tapeB (W+Int.ofNat i))=_
    rw [stopTape,←atLeft]
    exact authMarks i hi
  · intro z0 lo hi
    rw [endExact]
    change scanStop.tapeB z0=c.tapeB z0
    rw [stopTape]
    rw [←atLeft] at lo hi
    exact authOff z0 lo hi
  · intro z0 j hj
    rw [endExact]
    change texEpochLaneGuideRead D hg (scanStop.tapeB z0) j=_
    rw [stopTape]
    exact authOther z0 j hj
  · intro z0
    rw [endExact]
    change texEpochRecordLeftRead hg (scanStop.tapeB z0)=_
    rw [stopTape]
    exact authLeft z0
  · intro z0
    rw [endExact]
    change stationarySlotOld (texEpochRecordGuidePos hg) (scanStop.tapeB z0)=_
    rw [stopTape]
    exact authRaw z0

end TwoTapes.Physical.Preparation
