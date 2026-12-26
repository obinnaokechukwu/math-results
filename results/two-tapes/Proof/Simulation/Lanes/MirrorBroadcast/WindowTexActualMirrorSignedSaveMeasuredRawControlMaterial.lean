module
public import WindowTexOriginalSaveIncomingLaneSignedMeasured
public import WindowTexActualSuccessShiftMirrorRawControlMaterial
public import WindowTexOriginalFixedGuidePlaneOldRun
public import WindowTexActualEpochLaneGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact paid raw-control custody of the actual signed save.
Use the already measured per-prefix written cells and full
outside echo, not an expensive separate all-time row
elaboration. Each genuinely written cell is the original
record setter whose independent-control law is native.
This proves every physically charged prefix, including the
attained stop; no assumption about an unexecuted future. -/
theorem texActualMirrorSignedSaveMeasuredRawControlMaterial {a p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r)
    (incoming : Fin a→Fin g) (valid lastA : Fin a→Bool) (filler : Fin g)
    (dir : Motion) (dirLive : dir≠.stay)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (m : Nat) (mp : 0<m) (entry : c.state=0)
    (source : ∀ i<m,lastA (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB dir i)∧writesB (signedRulerAddress c.headB dir i)) :
    let raw : Table 2 a (TexOriginalSharedFrameB p b):=
      @texOriginalSaveIncomingLaneSignedTable p b a k g hp hd hh hr E lane incoming valid lastA filler dir
    let T : Table 2 a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b):=
      texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
    ∀ t≤m,∀ z,@texEpochMirrorRawControl p b hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) ((run T c t).tapeB z))=
      @texEpochMirrorRawControl p b hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) := by
  intro raw T t ht z
  let gr:=texEpochRecordGuidePos hg
  let seed:=texOriginalFixedGuidePlaneOldProject gr c
  let Q:=run raw seed
  have measured:=@texOriginalSaveIncomingLaneSignedMeasured p b a k g hp hd hh hr E lane incoming valid lastA filler dir dirLive
    m mp seed entry source ownsA ownsB writesB leaseA leaseB
  obtain ⟨_,_,_,_,_,_,ink,outside⟩:=measured t ht
  have relation:=(texOriginalFixedGuidePlaneOldRun gr raw c t).1
  have projection : stationarySlotOld gr ((run T c t).tapeB z)=(Q t).tapeB z :=
    congrArg (fun x=>x.tapeB z) relation
  change @texEpochMirrorRawControl p b hp hd hh hr (stationarySlotOld gr ((run T c t).tapeB z))=
    @texEpochMirrorRawControl p b hp hd hh hr (seed.tapeB z)
  rw [projection]
  by_cases written : ∃ i<t,z=signedRulerAddress seed.headB dir i
  · obtain ⟨i,hi,hz⟩:=written
    rw [hz]
    let addr:=signedRulerAddress seed.headB dir i
    let x:=seed.tapeA (seed.headA+Int.ofNat i)
    let w:=seed.tapeB addr
    let body:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))
    let dst:=texOriginalWriteRetainedTrack E lane (if valid x then incoming x else filler,valid x) (stationaryTaggedSlotData hp body)
    have actual : (Q t).tapeB addr=@texOriginalSharedRecordPut p b hp hd hh hr w dst (stationaryTaggedSlotLast body) := ink i hi
    change @texEpochMirrorRawControl p b hp hd hh hr ((Q t).tapeB addr)=@texEpochMirrorRawControl p b hp hd hh hr w
    rw [actual]
    exact @texEpochMirrorRawControlPutHeld p b hp hd hh hr w dst
  · have held : (Q t).tapeB z=seed.tapeB z :=
      outside z (fun i hi eq=>written ⟨i,hi,eq⟩)
    rw [held]

end TwoTapes.Physical.Preparation
