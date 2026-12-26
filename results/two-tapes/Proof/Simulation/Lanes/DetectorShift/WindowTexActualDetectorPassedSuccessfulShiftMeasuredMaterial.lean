module
public import WindowTexActualDetectorPassedShiftInletMaterial
public import WindowTexActualSuccessfulShiftReachesNextChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Local same-run successful shift receipt after the genuine
completed passing detector. The shift's fixed original lane
table acts on exactly the detector's attained physical tape/head
image at its launch. The actual measured causal fold yields
the next original signed W chart and emitted A strip, using the
accepted source child's real virtual execution and true saved
incoming glyphs. All physical clocks and owned visits are
retained. Mounting this bank in the one global P is separate. -/
theorem texActualDetectorPassedSuccessfulShiftMeasuredMaterial {p a b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (hA : 0<TexActualDetectorDeepRawA a)
    (lowRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→slotLow x=slotLow y)
    (highRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→shortHigh x=shortHigh y)
    (rightControl : ∀ x y,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) y)→parentRight x=parentRight y)
    (base tested : Configuration 90 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (Aj W Bc : Int) (m n K : Nat) (used head : Fin k→Nat) (mp : 0<m) (fit : ∀ j,used j≤m) (np : 10≤n) (Kp : 8≤K)
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (completed : TexActualDetectorFitPrefixChart (hRaw:=TexActualDetectorDeepRawA a) hp hd hh hr hg D E Aj W m used head base k tested)
    (passed : texOriginalActualFitPrefixFailed m used head k=false)
    (savedMark : ∀ j i,i<m→(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) j).2=decide (i<used j))
    (baseLow : ∀ i≤7*m,slotLow (base.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (baseHigh : ∀ i<m,shortHigh (base.tapeA (Aj+Int.ofNat i))=decide (i+1=m))
    (baseB : ∀ i<m,let y:=base.tapeB (signedRulerAddress (Bc-2) .left i); highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (baseZero : ∀ lane : Fin k,∀ z,W+Int.ofNat (6*m)<z→z≤Bc-2 →texEpochLaneGuideRead D hg (base.tapeB z) lane.castSucc=false)
    (baseRight : ∀ z,W≤z→z≤Bc-1 →parentRight (base.tapeB z)=decide (z=Bc-1))
    (baseWall : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (baseLeft : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (base.tapeB z)=decide (z=W))
    (baseSavedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (center : Fin k→Int) (reverse : Fin k→Bool)
    (entry out : TexActualVirtualRecordMaterial k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor : Nat)
    (rows : List (Fin k→Fin g))
    (actual : texActualVirtualRun source m cursor entry=some (out,rows))
    (oldFit : ∀ j,center j-(m:Int)≤entry.head j ∧ entry.head j≤center j+(m:Int))
    (oldChart : TexActualSignedWindowChartMaterial W m center reverse
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).1)
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).2) base out)
    (savedGlyph : ∀ j i,i<used j→
      (texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) j).1=
        entry.data j (texActualSignedWindowColumnMaterial center reverse m (6*m+1+i) j))
    (ownsA ownsB writesA writesB : Int→Prop)
    (wholeLease : ∀ i<K*m,ownsA (Aj+Int.ofNat i))
    (emitGrant : ∀ i<m,writesA (Aj+Int.ofNat i))
    (stageGrant : ∀ i≤6*m,writesA (Aj+Int.ofNat (m+i)))
    (bLease : ∀ z,W≤z→z≤Bc-1 → ownsB z)
    (wGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let z:=phaseSpliceView (0:Fin 73) tested
    let T:=texOriginalActualAllSuccessfulShiftTable hk hp hd hh hr hg D E slotLow shortHigh parentRight highB lowB
    let cost:=fun j : Fin k=>texOriginalActualSuccessfulShiftLanePaid W Bc m (used j)
    let paid:=texActualLaneClockMaterial cost k
    let R:=run T (texActualFixedLanePrefixSeedMaterial z (k-1))
    let y:=R paid
    let finish:=phaseSpliceView (0:Fin 73) y
    tested.state=texOriginalActualFitStickyLaunch false ∧
    (∀ t<paid,(R t).state≠texOriginalActualAllSuccessfulShiftStop k) ∧
    y.state=texOriginalActualAllSuccessfulShiftStop k ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ paid≤k*((2*n+82)*m) ∧
    TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used z k finish ∧
    TexActualSignedWindowChartMaterial W m (texActualSignedShiftedCenterMaterial center reverse used) reverse
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).1)
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).2) finish out ∧
    (∀ j i,i<used j→texEpochIncomingSlotDatum hp E (finish.tapeA (Aj+Int.ofNat i)) j=
      (out.data j (texActualSignedWindowColumnMaterial center reverse m i j),true)) ∧
    (∀ j i,i<m→(texEpochIncomingSlotDatum hp E (finish.tapeA (Aj+Int.ofNat i)) j).2=decide (i<used j)) := by
  intro z T cost paid R y finish
  have lowOld (u v : Fin (TexActualSuccessShiftA p a))
      (h : stationarySlotOld (by decide : 0<2) u=stationarySlotOld (by decide : 0<2) v) : slotLow u=slotLow v :=
    lowRaw u v (congrArg (texPreparedChildRawA hA hp) h)
  have highOld (u v : Fin (TexActualSuccessShiftA p a))
      (h : stationarySlotOld (by decide : 0<2) u=stationarySlotOld (by decide : 0<2) v) : shortHigh u=shortHigh v :=
    highRaw u v (congrArg (texPreparedChildRawA hA hp) h)
  have lowProtected (u v : Fin (TexActualSuccessShiftA p a))
      (h : texEpochIncomingSlotProtected hp u=texEpochIncomingSlotProtected hp v) : slotLow u=slotLow v :=
    lowRaw u v (texActualShiftPreparedRawProtectedMaterial hA hp u v h)
  have highProtected (u v : Fin (TexActualSuccessShiftA p a))
      (h : texEpochIncomingSlotProtected hp u=texEpochIncomingSlotProtected hp v) : shortHigh u=shortHigh v :=
    highRaw u v (texActualShiftPreparedRawProtectedMaterial hA hp u v h)
  have rightFactor (u v : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
      (h : stationarySlotOld (texEpochRecordGuidePos hg) u=stationarySlotOld (texEpochRecordGuidePos hg) v) : parentRight u=parentRight v :=
    rightControl u v (congrArg (texEpochMirrorRawControl hp hd hh hr) h)
  obtain ⟨passedMode,launch,atA,atB,prefChart,lowChart,bChart,zeroOutside,rightChart,wallChart,leftChart,savedLeft,oldNow,savedNow⟩ :=
    texActualDetectorPassedShiftInletMaterial hp hd hh hr hg D E slotLow shortHigh parentRight highB lowB
      lowProtected highProtected rightFactor base tested Aj W Bc m n used head mp np layout completed passed
      savedMark baseLow baseHigh baseB baseZero baseRight baseWall baseLeft baseSavedLeft center reverse entry out oldChart savedGlyph
  obtain ⟨early,terminal,visits,bound,chart⟩ :=
    texOriginalActualAllSuccessfulShiftMeasured hk hp hd hh hr hg hA D E slotLow shortHigh parentRight highB lowB
      lowOld highOld lowRaw highRaw rightControl z Aj W Bc m n K used mp fit np Kp layout launch atA atB
      prefChart lowChart bChart zeroOutside rightChart wallChart leftChart savedLeft ownsA ownsB writesA writesB
      wholeLease emitGrant stageGrant bLease wGrant
  obtain ⟨next,emitted,valid⟩ :=
    texActualSuccessfulShiftReachesNextChartMaterial hp hd hh hr hg hA D E Aj W m used fit z finish
      source cursor entry out rows actual center reverse oldFit oldNow savedNow chart
  exact ⟨passedMode,early,terminal,visits,bound,chart,next,emitted,valid⟩

end TwoTapes.Physical.Preparation
