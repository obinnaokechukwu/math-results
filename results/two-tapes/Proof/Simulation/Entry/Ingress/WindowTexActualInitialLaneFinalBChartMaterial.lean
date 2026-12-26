module
public import WindowTexActualInitialLaneStationaryAndGuideCustodyMaterial
public import WindowTexActualInitialLaneWAndSignGuideCustodyMaterial
public import WindowTexActualInitialLaneShortBCustodyMaterial
public import WindowTexActualInitialLaneNextMirrorChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Complete selected B chart transport from the actual measured
phase field receipts. This keeps original stationary raw words,
future entering cues, true D-left/high, W-left/high, all earlier
signs, actual short ruler and the precise mirror uniqueness (or
actual last-lane erasure). Every writer's independent field grant
is used, never a guessed old blank tape or future state. -/
theorem texActualInitialLaneFinalBChartMaterial {p b k r : Nat}
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (before reflected cleaned signed high cleared trailing final : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (Dp W B0 mirror sign trailingAt : Int) (L m : Nat) (Lp : 0<L) (negative lastLane : Bool)
    (adjacent : W=Dp+Int.ofNat (4*L+1))
    (gap : W+Int.ofNat (6*m)<B0)
    (signLo : W+Int.ofNat (6*m)<sign) (signHi : sign<mirror)
    (trailCap : trailingAt≤Dp+Int.ofNat (4*L))
    (oldUnique : ∀ z,Dp≤z → z≤mirror → texEpochMirrorHighMarker G hg (before z)=decide (z=mirror))
    (oldDLeft : ∀ i≤4*L,texEpochRecordLeftRead hg (before (Dp+Int.ofNat i))=decide (i=0))
    (oldWLeft : ∀ z,W≤z → z<mirror → texEpochRecordLeftRead hg (before z)=decide (z=W))
    (oldWHigh : ∀ i≤6*m,texEpochLaneGuideRead G hg (before (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (reflectShort : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (reflected (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m))
    (reflectStation : ∀ i≤4*L,reflected (Dp+Int.ofNat i)=before (Dp+Int.ofNat i))
    (reflectPayload : ∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (reflected z)=stationarySlotPayload (texEpochRecordGuidePos hg) (before z))
    (cleanupExterior : ∀ z,z≠mirror → cleaned z=reflected z)
    (cleanRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (cleaned z)=stationarySlotOld (texEpochRecordGuidePos hg) (reflected z))
    (cleanupClear : lastLane=true → texEpochRecordLeftRead hg (cleaned mirror)=false ∧
      ∀ j,texEpochLaneGuideRead G hg (cleaned mirror) j=false)
    (cleanupEcho : lastLane=false → cleaned=reflected)
    (signRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (signed z)=stationarySlotOld (texEpochRecordGuidePos hg) (cleaned z))
    (signLeft : ∀ z,texEpochRecordLeftRead hg (signed z)=texEpochRecordLeftRead hg (cleaned z))
    (signOther : ∀ z,∀ l : Fin (k+1),l≠Fin.last k → texEpochLaneGuideRead G hg (signed z) l=texEpochLaneGuideRead G hg (cleaned z) l)
    (signRead : texEpochLaneGuideRead G hg (signed sign) (Fin.last k)=negative)
    (signExterior : ∀ z,z≠sign → signed z=cleaned z)
    (highD : ∀ i≤4*L,texEpochLaneGuideRead G hg (high (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L))
    (highHeld : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (high z)=stationarySlotOld (texEpochRecordGuidePos hg) (signed z) ∧
      texEpochRecordLeftRead hg (high z)=texEpochRecordLeftRead hg (signed z) ∧
      ∀ l : Fin (k+1),l≠Fin.last k → texEpochLaneGuideRead G hg (high z) l=texEpochLaneGuideRead G hg (signed z) l)
    (highExterior : ∀ z,(∀ i≤4*L,z≠Dp+Int.ofNat i) → high z=signed z)
    (clearHeld : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (cleared z)=stationarySlotOld (texEpochRecordGuidePos hg) (high z) ∧
      texEpochRecordLeftRead hg (cleared z)=texEpochRecordLeftRead hg (high z) ∧
      ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead G hg (cleared z) l=texEpochLaneGuideRead G hg (high z) l)
    (clearExterior : ∀ z,(∀ i≤4*L,z≠Dp+Int.ofNat i) → cleared z=high z)
    (trailRaw : ∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (trailing (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (cleared (Dp+Int.ofNat i)))
    (trailHeld : ∀ z,texEpochRecordLeftRead hg (trailing z)=texEpochRecordLeftRead hg (cleared z) ∧
      ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead G hg (trailing z) l=texEpochLaneGuideRead G hg (cleared z) l)
    (trailExterior : ∀ z,z≠trailingAt → (∀ i≤6*m,z≠W+Int.ofNat i) → trailing z=cleared z)
    (backEcho : final=trailing) :
    (∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (final (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (before (Dp+Int.ofNat i))) ∧
    (∀ i≤4*L,texEpochRecordLeftRead hg (final (Dp+Int.ofNat i))=decide (i=0)) ∧
    (∀ i≤4*L,texEpochLaneGuideRead G hg (final (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L)) ∧
    (∀ j : Fin k,j≠lane → ∀ i≤4*L,texEpochLaneGuideRead G hg (final (Dp+Int.ofNat i)) j.castSucc=
      texEpochLaneGuideRead G hg (before (Dp+Int.ofNat i)) j.castSucc) ∧
    (∀ z,W≤z → z<mirror → texEpochRecordLeftRead hg (final z)=decide (z=W)) ∧
    (∀ i≤6*m,texEpochLaneGuideRead G hg (final (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) ∧
    (∀ z,W≤z → z≤mirror → texEpochLaneGuideRead G hg (final z) (Fin.last k)=
      (if z=sign then negative else if z=mirror∧lastLane=true then false else texEpochLaneGuideRead G hg (before z) (Fin.last k))) ∧
    (∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (final (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m)) ∧
    (∀ z,Dp≤z → z≤mirror → texEpochMirrorHighMarker G hg (final z)=(if lastLane then false else decide (z=mirror))) := by
  have beforeW : Dp+Int.ofNat (4*L)<W := by rw [adjacent]; exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) Dp
  have wSign : W<sign := (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le (6*m)))).trans_lt signLo
  have wMirror : W≤mirror := (wSign.trans signHi).le
  have away (z : Int) (h : W≤z) (i : Nat) (hi : i≤4*L) : z≠Dp+Int.ofNat i :=
    ne_of_gt (((Int.add_le_add_left (Int.ofNat_le.mpr hi) Dp).trans_lt beforeW).trans_le h)
  obtain ⟨raw,left,future⟩:=texActualInitialLaneStationaryAndGuideCustodyMaterial G hg lane before reflected cleaned signed
    high cleared trailing final Dp mirror L
    (fun i h=>ne_of_lt (((Int.add_le_add_left (Int.ofNat_le.mpr h) Dp).trans_lt beforeW).trans_le wMirror))
    reflectStation cleanupExterior signRaw signLeft signOther highHeld clearHeld trailRaw trailHeld backEcho
  have extraNe : Fin.last k≠lane.castSucc := by
    intro same
    have v:=congrArg (fun l : Fin (k+1)=>l.val) same
    change k=lane.val at v
    omega
  have newDLeft (i : Nat) (h : i≤4*L) := (left i h).trans (oldDLeft i h)
  have newDHigh (i : Nat) (h : i≤4*L) : texEpochLaneGuideRead G hg (final (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L) := by
    rw [backEcho]
    exact ((trailHeld _).2 _ extraNe).trans (((clearHeld _).2.2 _ extraNe).trans (highD i h))
  obtain ⟨wLeftUpdate,wExtraUpdate⟩:=texActualInitialLaneWAndSignGuideCustodyMaterial G hg lane before reflected cleaned signed
    high cleared trailing final W sign mirror negative lastLane reflectPayload cleanupExterior cleanupClear cleanupEcho
    signLeft signRead signExterior (fun z h=>highExterior z (away z h)) (fun z h=>clearExterior z (away z h))
    trailHeld backEcho
  have newWLeft (z : Int) (h : W≤z) (lt : z<mirror) : texEpochRecordLeftRead hg (final z)=decide (z=W) := by
    rw [wLeftUpdate z h lt.le,ite_eq_right (fun both=> (ne_of_lt lt) both.1)]
    exact oldWLeft z h lt
  have newWHigh (i : Nat) (h : i≤6*m) : texEpochLaneGuideRead G hg (final (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m) := by
    have lo : W≤W+Int.ofNat i := Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have signLt : W+Int.ofNat i<sign := (Int.add_le_add_left (Int.ofNat_le.mpr h) W).trans_lt signLo
    have mirrorLt : W+Int.ofNat i<mirror := signLt.trans signHi
    rw [wExtraUpdate _ lo mirrorLt.le,ite_eq_right (ne_of_lt signLt),ite_eq_right (fun both=>(ne_of_lt mirrorLt) both.1)]
    exact oldWHigh i h
  have bShort:=texActualInitialLaneShortBCustodyMaterial hg hb hp hB hd hr reflected cleaned signed high cleared trailing final
    Dp W B0 trailingAt L m trailCap beforeW gap reflectShort cleanRaw signRaw (fun z=>(highHeld z).1) (fun z=>(clearHeld z).1)
    trailExterior backEcho
  have nextMirror:=texActualInitialLaneNextMirrorChartMaterial G hg before final Dp W mirror sign L Lp negative lastLane
    adjacent wSign signHi oldUnique oldWLeft newDLeft newDHigh wLeftUpdate wExtraUpdate
  exact ⟨raw,newDLeft,newDHigh,future,newWLeft,newWHigh,wExtraUpdate,bShort,nextMirror⟩

end TwoTapes.Physical.Preparation
