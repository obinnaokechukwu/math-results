module
public import WindowTexActualSelectedFirstOptionalMirrorCleanupMaterial
public import WindowUnaryShortARulerRewind
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original four-state post-broadcast cleanup and actual
A1 rewind. The mirror remains parked, no new row or motion. -/
def texActualSelectedFirstCleanupRewindTableMaterial {p a b k r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lastLane : Bool) :
    Table 4 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b) :=
  phaseSpliceTable (texActualSelectedFirstOptionalMirrorCleanupTableMaterial D hg lastLane)
    (signedRulerDriveTable (texActualRetainedOriginReadMaterial h0 hN hw ha hA hp) .left .stay false) (1:Fin 2) (0:Fin 2)

/-- Actual original one paid cleanup then width+1 paid
origin rewind on precisely the reached cleanup outcome.
The endpoint is A1 and the old B high, with all raw B,
other B cells and entire A retained exactly. -/
theorem texActualSelectedFirstCleanupRewindMeasuredMaterial {p a b k r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lastLane : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (entry : c.state=0) (A1 : Int) (width : Nat) (pose : c.headA=A1+Int.ofNat width)
    (origin : ∀ i≤width,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int→Prop) (leaseA : ∀ i≤width,ownsA (A1+Int.ofNat i))
    (parkB : ownsB c.headB) (grant : lastLane=true → writesB c.headB) :
    let T:=texActualSelectedFirstCleanupRewindTableMaterial h0 hN hw ha hA hp D hg lastLane
    let seed:=phaseSpliceOldCfg 2 c
    let paid:=1+(width+1)
    let y:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 3 ownsA ownsB ∧
    y.headA=A1 ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧
    (∀ z,z≠c.headB → y.tapeB z=c.tapeB z) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (lastLane=true → texEpochRecordLeftRead hg (y.tapeB c.headB)=false ∧
      ∀ j,texEpochLaneGuideRead D hg (y.tapeB c.headB) j=false) ∧
    (lastLane=false → y.tapeB=c.tapeB) := by
  intro T seed paid y
  let A : Table 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b):=
    texActualSelectedFirstOptionalMirrorCleanupTableMaterial (a:=TexActualSuccessShiftA p a) (b:=b) D hg lastLane
  let B:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) (texActualRetainedOriginReadMaterial h0 hN hw ha hA hp) .left .stay false
  let x:=run A c 1
  let mid:=phaseSpliceView (0:Fin 2) x
  have parkA : ownsA c.headA := by rw [pose]; exact leaseA width le_rfl
  obtain ⟨first,finish,exterior,raw,cleared,echo⟩:=
    texActualSelectedFirstOptionalMirrorCleanupMeasuredMaterial D hg lastLane c entry ownsA ownsB writesB parkA parkB grant
  have exactFinish : x=⟨1,c.tapeA,if lastLane then overwrite c.tapeB c.headB
      (texEpochMirrorHighStamp D hg (c.tapeB c.headB) false) else c.tapeB,c.headA,c.headB⟩ := finish
  have sameA : mid.tapeA=c.tapeA := by
    change x.tapeA=c.tapeA
    rw [exactFinish]
  have atA : mid.headA=A1+Int.ofNat ((width+1)-1) := by
    change x.headA=_
    have nEq : width+1-1=width := by omega
    rw [exactFinish,pose,nEq]
  have atB : mid.headB=c.headB := by
    change x.headB=c.headB
    rw [exactFinish]
  have guide (i : Nat) (hi : i<width+1) :
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (mid.tapeA (A1+Int.ofNat i))=decide (i=0) := by
    rw [sameA]
    exact origin i (by omega)
  have measured:=shortARulerRewind (texActualRetainedOriginReadMaterial h0 hN hw ha hA hp) mid A1 (width+1)
    (by omega) rfl atA guide ownsA ownsB (fun i hi=>leaseA i (by omega)) (by rw [atB]; exact parkB)
  have second : TexEpochMeasuredBankCut B mid (width+1) 1 ownsA ownsB :=
    ⟨measured.1,congrArg Configuration.state measured.2.1,measured.2.2⟩
  obtain ⟨whole,endPose⟩:=texEpochMeasuredBankAppend A B c 1 (width+1) 1 0 1 ownsA ownsB first second (by omega)
  have final : y=⟨3,c.tapeA,x.tapeB,A1,c.headB⟩ := by
    have physical : y=phaseSpliceNewCfg 2 (run B mid (width+1)) := endPose
    rw [physical,measured.2.1,sameA,atB]
    rfl
  refine ⟨whole,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [final]
  · rw [final]
  · rw [final]
  · intro z hz
    rw [final]
    exact exterior z hz
  · intro z
    rw [final]
    exact raw z
  · intro yes
    rw [final]
    exact cleared yes
  · intro no
    rw [final]
    exact echo no

end TwoTapes.Physical.Preparation
