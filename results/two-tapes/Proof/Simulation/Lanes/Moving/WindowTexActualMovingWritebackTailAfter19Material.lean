module
public import WindowTexActualMovingWritebackRetainedTailMaterial
public import WindowTexOriginalActualEmittedRuntimeMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original retained tail starts from exactly the physical chart reached by the emitted prefix. Its measured native run is unchanged; all input charts follow from the actual prefix tape and payload preservation. -/
theorem texActualMovingWritebackTailAfter19Material {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (old : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (A1 D0 W S trail : Int) (L m K n : Nat) (mp : 0<m) (counts : Nat → Nat)
    (layout : W=D0+Int.ofNat (4*L)+1) (Sbound : W+Int.ofNat (6*m)≤S)
    (atA : c.headA=A1+Int.ofNat ((1+n)*(K*m)))
    (atB : c.headB=texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts n))
    (sameA : c.tapeA=old.tapeA)
    (samePayload : ∀ v,stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB v)=stationarySlotPayload (texEpochRecordGuidePos hg) (old.tapeB v))
    (inside : ∀ d≤texOriginalActualEmittedCount counts n+6*m,D0≤texWindowTemplateBAddress reverse trail d∧texWindowTemplateBAddress reverse trail d≤D0+Int.ofNat (4*L))
    (home : ∀ z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (old.tapeA z)=decide (z=A1))
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (old.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (wLeft : ∀ z,W≤z → z≤S → texEpochRecordLeftRead hg (old.tapeB z)=decide (z=W))
    (sLeft : ∀ z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (old.tapeB z)=decide (z=D0))
    (wWall : ∀ z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (old.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (clear : ∀ z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (old.tapeB z) (Fin.last k)=false)
    (ownsA ownsB writesA writesB : Int → Prop)
    (homeLease : ∀ z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (stageGrant : ∀ i≤6*m,writesA (A1+Int.ofNat i))
    (leaseB : ∀ z,D0≤z → z≤S → ownsB z)
    (grant : ∀ d≤texOriginalActualEmittedCount counts n+6*m,writesB (texWindowTemplateBAddress reverse trail d)) :
    let origin:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
    let windowLeft:=texEpochRecordLeftRead (b:=TexOriginalSharedFrameB p b) hg
    let edge:=fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let stamp:=texOriginalActualStationaryEdgeTable (a:=TexActualSuccessShiftA p a) D hg true
    let crossL:=texOriginalActualRetainedLeaveLocalWLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let crossR:=texOriginalActualRetainedLeaveStationaryEdge (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let homeA:=taggedSeekTable .a .reverse origin (fun _ : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>false)
    let seekWL:=taggedSeekTable .b .forward (fun _ : Fin (TexActualSuccessShiftA p a)=>false) windowLeft
    let findW:=phaseSpliceTable (phaseSpliceTable homeA crossR (1:Fin 2) (0:Fin 2)) seekWL (3:Fin 4) (0:Fin 2)
    let seekW:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) windowLeft
    let capture:=texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg false texEpochSlotOneWindowCap
    let rewind:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) origin .left .stay false
    let prepare:=phaseSpliceTable capture rewind (1:Fin 2) (0:Fin 2)
    let findEdge:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) edge
    let returnBank:=phaseSpliceTable (phaseSpliceTable seekW crossL (1:Fin 2) (0:Fin 2)) findEdge (3:Fin 4) (0:Fin 2)
    let prepReturn:=phaseSpliceTable prepare returnBank (3:Fin 4) (0:Fin 6)
    let deposit:=texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg reverse
    let retained:=phaseSpliceTable prepReturn deposit (9:Fin 10) (0:Fin 2)
    let consume:=phaseSpliceTable (texOriginalActualRetainedEdgeRewindTable (a:=TexActualSuccessShiftA p a) edge reverse)
      (texOriginalActualStationaryEdgeTable (a:=TexActualSuccessShiftA p a) D hg false) (1:Fin 2) (0:Fin 2)
    let wallSeek:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) edge
    let p8:=phaseSpliceTable stamp findW (1:Fin 2) (0:Fin 6)
    let p20:=phaseSpliceTable p8 retained (7:Fin 8) (0:Fin 12)
    let p24:=phaseSpliceTable p20 consume (19:Fin 20) (0:Fin 4)
    let p30:=phaseSpliceTable p24 findW (23:Fin 24) (0:Fin 6)
    let T:=phaseSpliceTable p30 wallSeek (29:Fin 30) (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 12 (phaseSpliceOldCfg 6 c))))
    let H:=D0+Int.ofNat (4*L)
    let aPaid:=(c.headA-A1).toNat+1+1+(W-(c.headB+1)).toNat+1
    let rPaid:=(6*m+1)+(6*m+1)+((6*m+1)+1+((H-c.headB).toNat+1))+(6*m+1)
    let fPaid:=6*m+1+1+(W-(c.headB+1)).toNat+1
    let paid:=1+aPaid+rPaid+(6*m+1+1)+fPaid+(6*m+1)
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=31 ∧ y.headA=A1 ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (y.tapeB (texWindowTemplateBAddress reverse c.headB i))) lane=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane) ∧
    (∀ j≠lane,∀ z,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) j=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) j) ∧
    (∀ z,(∀ i≤6*m,z≠texWindowTemplateBAddress reverse c.headB i) → y.tapeB z=c.tapeB z) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ z,(∀ i≤6*m,z≠A1+Int.ofNat i) → y.tapeA z=c.tapeA z)  := by
  intro origin windowLeft edge stamp crossL crossR homeA seekWL findW seekW capture rewind prepare findEdge returnBank prepReturn deposit retained consume wallSeek p8 p20 p24 p30 T seed H aPaid rPaid fPaid paid R y
  let C:=texOriginalActualEmittedCount counts n
  have coords (d i:Nat):texWindowTemplateBAddress reverse (texWindowTemplateBAddress reverse trail d) i=
      texWindowTemplateBAddress reverse trail (d+i):=by
    have cast:Int.ofNat (d+i)=Int.ofNat d+Int.ofNat i:=Int.natCast_add d i
    cases reverse
    · change trail+Int.ofNat d+Int.ofNat i=trail+Int.ofNat (d+i)
      rw [cast]
      omega
    · change trail-Int.ofNat d-Int.ofNat i=trail-Int.ofNat (d+i)
      rw [cast]
      omega
  have bound:(0:Int)≤Int.ofNat ((1+n)*(K*m)):=Int.ofNat_le.mpr (Nat.zero_le _)
  have nn:(0:Int)≤Int.ofNat (6*m):=Int.ofNat_le.mpr (Nat.zero_le _)
  have aRange:A1≤c.headA:=by rw [atA]; omega
  have edgeRange:D0≤c.headB∧c.headB≤H:=by
    rw [atB]
    exact inside C (Nat.le_add_right _ _)
  have localInside (i:Nat)(hi:i≤6*m):D0≤texWindowTemplateBAddress reverse c.headB i∧
      texWindowTemplateBAddress reverse c.headB i≤H:=by
    rw [atB,coords]
    exact inside _ (by omega)
  have leftSame (v:Int):texEpochRecordLeftRead hg (c.tapeB v)=texEpochRecordLeftRead hg (old.tapeB v):=by
    unfold texEpochRecordLeftRead
    rw [samePayload v]
  have guideSame (v:Int):texEpochLaneGuideRead D hg (c.tapeB v) (Fin.last k)=texEpochLaneGuideRead D hg (old.tapeB v) (Fin.last k):=by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [samePayload v]
  have leftChart (v:Int)(lo:c.headB<v)(hi:v≤W):texEpochRecordLeftRead hg (c.tapeB v)=decide (v=W):=by
    rw [leftSame]
    by_cases within:v≤H
    · have start:D0≤v:=by have h:=edgeRange.1; omega
      have notStart:v≠D0:=by have h:=edgeRange.1; omega
      have notW:v≠W:=by change v≤D0+Int.ofNat (4*L) at within; omega
      rw [sLeft v start within,decide_eq_false notStart,decide_eq_false notW]
    · have exactWall:v=W:=by change ¬v≤D0+Int.ofNat (4*L) at within; omega
      rw [exactWall]
      exact wLeft _ le_rfl (by omega)
  exact texActualMovingWritebackRetainedTailMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse c entry A1 D0 W L m mp
    layout aRange edgeRange localInside
    (fun v lo hi=>by rw [sameA]; exact home v lo (by rw [←atA]; exact hi))
    (by rw [sameA]; exact cap)
    leftChart
    (fun v lo hi=>(leftSame v).trans (wLeft v lo (hi.trans Sbound)))
    (fun v lo hi=>(guideSame v).trans (wWall v lo hi))
    (fun v lo hi=>(guideSame v).trans (clear v lo hi))
    ownsA ownsB writesA writesB (fun v lo hi=>homeLease v lo (by rw [←atA]; exact hi)) stageGrant
    (fun v lo hi=>leaseB v lo (hi.trans Sbound))
    (fun i hi=>by rw [atB,coords]; exact grant _ (by omega))

end TwoTapes.Physical.Preparation
