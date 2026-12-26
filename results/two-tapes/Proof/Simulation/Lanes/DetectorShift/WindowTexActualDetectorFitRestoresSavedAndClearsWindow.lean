module
public import WindowTexActualDetectorFitSavedPrefixRestores
public import WindowTexActualDetectorParkedReverse
public import WindowTexOriginalMeasuredWriteBankAppend
public import WindowTexOriginalActualSavedLeftSeekOnly
public import WindowTexActualEpochClearSelectedGuideSpan
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual per-lane fit inlet: read the current shared saved-strip
marker; restore precisely its real m-cell glyph/valid prefix to
the repainted active slot; rewind only to the actual W-high
through the bounded saved band, then clear the selected trial
guide across W. No old A payload or old guide is presumed. -/
theorem texActualDetectorFitRestoresSavedAndClearsWindow {p hRaw b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (low high : Fin ((2*TexOriginalDirectDonorA p hRaw))→Bool)
    (lowFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→low x=low y)
    (highFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→high x=high y)
    (c : Configuration 2 ((2*TexOriginalDirectDonorA p hRaw)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (entry : c.state=0) (W : Int) (m used : Nat) (mp : 0<m) (fit : used≤m)
    (atWall : c.headB=W+Int.ofNat (6*m))
    (ruler : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (saved : ∀ i<m,(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (c.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) lane).2=decide (i<used))
    (wall : ∀ z,W+Int.ofNat (6*m)≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→ ownsB z)
    (grant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let seek:=texOriginalActualSavedLeftSeekRows (a:=(2*TexOriginalDirectDonorA p hRaw)) hg
    let restore:=phaseSpliceTable (texActualDetectorSignedCaptureTable (h:=hRaw) hp hd hh hr E lane hg false high)
      (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) low .left .stay false) (1:Fin 2) (0:Fin 2)
    let first:=phaseSpliceTable seek restore (1:Fin 2) (0:Fin 4)
    let rewind:=taggedSeekTable .b .reverse (fun _ : Fin ((2*TexOriginalDirectDonorA p hRaw))=>false)
      (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    let second:=phaseSpliceTable first rewind (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))) (0:Fin 2)
    let clear:=texEpochClearSelectedStationaryGuideTable (a:=(2*TexOriginalDirectDonorA p hRaw)) (b:=TexActualDetectorRawB p b) D hg lane
    let T:=phaseSpliceTable second clear (phaseSpliceNewMode 6 (1:Fin 2)) (0:Fin 2)
    let paid:=(m+2)+(m+m)+(2*m+1)+(6*m+1)
    let R:=run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 c)))
    let y:=R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 8 (1:Fin 2)) ∧ y.state=phaseSpliceNewMode 8 (1:Fin 2) ∧
    y.headA=c.headA ∧ y.headB=W ∧
    (∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat i)
      (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used) ∧ high w=decide (i+1=m) ∧ low w=decide (i=0)) ∧
    (∀ i<m,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) lane) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ i≤6*m,texEpochLaneGuideRead D hg (y.tapeB (W+Int.ofNat i)) lane.castSucc=false) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,z<W∨W+Int.ofNat (6*m)<z→y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro seek restore first rewind second clear T paid R y
  let S:=W+Int.ofNat (7*m+1)
  have park : ownsA c.headA := by simpa using (leaseA 0 mp).1
  have seekRun:=texOriginalActualSavedLeftSeekOnly hg c entry W m atWall
    (fun i hi=>by rw [atWall]; exact savedLeft i hi) ownsA ownsB park
    (fun i hi=>by
      rw [atWall]
      apply leaseB
      · change W≤W+((6*m:Nat):Int)+(i:Int)
        omega
      · change W+((6*m:Nat):Int)+(i:Int)≤W+((8*m:Nat):Int)
        omega)
  let seekStop : Configuration 2 ((2*TexOriginalDirectDonorA p hRaw)) _ :=⟨1,c.tapeA,c.tapeB,c.headA,S⟩
  have seekMeasured : TexOriginalMeasuredWriteBank seek c (m+2) seekStop ownsA ownsB :=
    ⟨seekRun.1,seekRun.2.1,seekRun.2.2⟩
  let x:=phaseSpliceView (0:Fin 2) seekStop
  obtain ⟨restoreEarly,restoreState,restoreA,restoreB,restoreTape,valid,datum,heldProtected,other,restoreVisits⟩ :=
    texActualDetectorFitSavedPrefixRestores hp hd hh hr hg E lane low high lowFactors highFactors x m used mp fit rfl ruler saved
      ownsA ownsB writesA leaseA (fun i hi=>by change ownsB (S+Int.ofNat i); apply leaseB <;> dsimp [S] <;> omega)
  let restored:=run restore (phaseSpliceOldCfg 2 x) (m+m)
  have restoreMeasured : TexOriginalMeasuredWriteBank restore (phaseSpliceView (0:Fin 4) seekStop) (m+m) restored ownsA ownsB := by
    refine ⟨?_,rfl,restoreVisits⟩
    rw [show restored.state=phaseSpliceNewMode 2 (1:Fin 2) from restoreState]; exact restoreEarly
  have join:=texOriginalMeasuredWriteBankAppend seek restore c seekStop (0:Fin 4) restored (m+2) (m+m) (by omega)
    ownsA ownsB seekMeasured restoreMeasured
  let z:=phaseSpliceView (0:Fin 2) restored
  have zB : z.headB=W+Int.ofNat (8*m) := by
    rw [show z.headB=S+Int.ofNat (m-1) from restoreB]
    change W+((7*m+1:Nat):Int)+((m-1:Nat):Int)=W+((8*m:Nat):Int)
    omega
  have zA : z.headA=c.headA := restoreA
  have zTape : z.tapeB=c.tapeB := restoreTape
  have range : W+Int.ofNat (6*m)≤z.headB := by
    rw [zB]
    change W+((6*m:Nat):Int)≤W+((8*m:Nat):Int)
    omega
  have wallNow (w : Int) (lo : W+Int.ofNat (6*m)≤w) (hi : w≤z.headB) :
      texEpochLaneGuideRead D hg (z.tapeB w) (Fin.last k)=decide (w=W+Int.ofNat (6*m)) := by
    rw [zTape]; exact wall w lo (by rwa [zB] at hi)
  have reverseRun:=texActualDetectorParkedBReverse (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)) z rfl
    (W+Int.ofNat (6*m)) range wallNow ownsA ownsB (by rw [zA]; exact park)
    (fun w lo hi=>leaseB w (by
      change W+((6*m:Nat):Int)≤w at lo
      omega) (by rwa [zB] at hi))
  have reverseClock : (z.headB-(W+Int.ofNat (6*m))).toNat+1=2*m+1 := by
    rw [zB]
    change (W+((8*m:Nat):Int)-(W+((6*m:Nat):Int))).toNat+1=2*m+1
    omega
  rw [reverseClock,zA] at reverseRun
  let reverseStop : Configuration 2 ((2*TexOriginalDirectDonorA p hRaw)) _ :=
    ⟨1,z.tapeA,c.tapeB,c.headA,W+Int.ofNat (6*m)⟩
  have reverseMeasured : TexOriginalMeasuredWriteBank rewind z (2*m+1) reverseStop ownsA ownsB := by
    refine ⟨reverseRun.1,?_,reverseRun.2.2⟩
    rw [reverseRun.2.1,zTape]
  have join2:=texOriginalMeasuredWriteBankAppend first rewind (phaseSpliceOldCfg 4 c) (phaseSpliceNewCfg 2 restored)
    (0:Fin 2) reverseStop ((m+2)+(m+m)) (2*m+1) (by omega) ownsA ownsB join reverseMeasured
  rw [show (phaseSpliceNewCfg 2 restored).state=phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2)) from congrArg (phaseSpliceNewMode 2) restoreState] at join2
  let u:=phaseSpliceView (0:Fin 2) reverseStop
  let zone:=fun z0 : Int=>W≤z0 ∧ z0≤W+Int.ofNat (6*m) ∧ writesB z0
  have seen (i : Nat) (hi : i≤6*m) : texEpochRecordLeftRead hg (u.tapeB (u.headB-Int.ofNat i))=decide (i=6*m) := by
    change texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat (6*m)-Int.ofNat i))=_
    have pos : W+Int.ofNat (6*m)-Int.ofNat i=W+Int.ofNat (6*m-i) := by
      change W+((6*m:Nat):Int)-(i:Int)=W+((6*m-i:Nat):Int)
      omega
    rw [pos,left _ (Nat.sub_le _ _)]
    exact decide_eq_decide.mpr (by omega)
  have leaseNow (i : Nat) (hi : i≤6*m) : ownsB (u.headB-Int.ofNat i) ∧ zone (u.headB-Int.ofNat i) := by
    change ownsB (W+Int.ofNat (6*m)-Int.ofNat i) ∧ zone _
    have lo : W≤W+Int.ofNat (6*m)-Int.ofNat i := by
      change W≤W+((6*m:Nat):Int)-(i:Int)
      omega
    have above : W+Int.ofNat (6*m)-Int.ofNat i≤W+Int.ofNat (6*m) := by
      change W+((6*m:Nat):Int)-(i:Int)≤W+((6*m:Nat):Int)
      omega
    have leaseHi : W+Int.ofNat (6*m)-Int.ofNat i≤W+Int.ofNat (8*m) := by
      change W+((6*m:Nat):Int)-(i:Int)≤W+((8*m:Nat):Int)
      omega
    have addr : W+Int.ofNat (6*m)-Int.ofNat i=W+Int.ofNat (6*m-i) := by
      change W+((6*m:Nat):Int)-(i:Int)=W+((6*m-i:Nat):Int)
      omega
    have allowed : writesB (W+Int.ofNat (6*m)-Int.ofNat i) := by
      rw [addr]
      exact grant _ (Nat.sub_le _ _)
    exact ⟨leaseB _ lo leaseHi,lo,above,allowed⟩
  obtain ⟨clearEarly,clearState,clearA,clearB,clearHeld,clearFields,clearZero,clearOff⟩ :=
    texEpochActuallyClearsSelectedGuideSpan D hg lane u (6*m) rfl seen ownsA ownsB zone park leaseNow
  let clearStop:=run clear u (6*m+1)
  have clearMeasured : TexOriginalMeasuredWriteBank clear (phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 6 reverseStop)) (6*m+1) clearStop ownsA ownsB := by
    refine ⟨?_,rfl,?_⟩
    · rw [show clearStop.state=1 from clearState]
      intro t ht
      change (run clear u t).state≠(1:Fin 2)
      rw [clearEarly t ht]
      decide
    · intro t ht; exact (clearHeld t ht).2
  have joined:=texOriginalMeasuredWriteBankAppend second clear (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 c)) (phaseSpliceNewCfg 6 reverseStop)
    (0:Fin 2) clearStop ((m+2)+(m+m)+(2*m+1)) (6*m+1) (by omega) ownsA ownsB join2 clearMeasured
  have endExact : y=phaseSpliceNewCfg 8 clearStop := joined.atStop
  have finalA : clearStop.tapeA=restored.tapeA := (clearHeld _ le_rfl).1
  have outputA : y.tapeA=restored.tapeA := by
    rw [endExact]
    exact finalA
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,joined.visits⟩
  · have early := joined.first
    rw [show (phaseSpliceNewCfg 8 clearStop).state=phaseSpliceNewMode 8 (1:Fin 2) from congrArg (phaseSpliceNewMode 8) clearState] at early
    exact early
  · rw [endExact]; exact congrArg (phaseSpliceNewMode 8) clearState
  · rw [endExact]; exact clearA
  · rw [endExact]; change clearStop.headB=W; rw [clearB]; change W+Int.ofNat (6*m)-Int.ofNat (6*m)=W; omega
  · intro i hi; rw [outputA]; exact valid i hi
  · intro i hi; rw [outputA]; exact datum i hi
  · intro z0; rw [outputA]; exact heldProtected z0
  · intro j hj z0; rw [outputA]; exact other j hj z0
  · intro i hi; rw [endExact]; change texEpochLaneGuideRead D hg (clearStop.tapeB (W+Int.ofNat i)) lane.castSucc=false
    have pose : u.headB-Int.ofNat (6*m-i)=W+Int.ofNat i := by
      change W+((6*m:Nat):Int)-((6*m-i:Nat):Int)=W+(i:Int)
      omega
    rw [←pose]; exact clearZero _ (Nat.sub_le _ _)
  · intro z0; rw [endExact]; exact clearFields _ le_rfl z0
  · intro z0 away; rw [endExact]
    exact clearOff _ le_rfl z0 (by intro h; exact away.elim (fun lo=>not_lt_of_ge h.1 lo) (fun hi=>not_lt_of_ge h.2.1 hi))

end TwoTapes.Physical.Preparation
