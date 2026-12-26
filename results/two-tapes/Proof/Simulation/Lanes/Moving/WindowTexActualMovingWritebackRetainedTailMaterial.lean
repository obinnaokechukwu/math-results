module
public import WindowTexActualMovingWritebackRetainedFirst24Material
public import WindowTexOriginalActualShiftFindsActiveStageInlet
public import WindowTexOriginalRetainedRightGuideMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual post-emitted selected writeback tail. From the
genuinely reached first-nonemitted slot and stationary trailing
edge, physically stamp that edge, capture current W via slot1,
deposit full glyph/mark in signed direction, consume the edge,
and reanchor A1/W-high. No stale stationary high is used. -/
theorem texActualMovingWritebackRetainedTailMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (A1 D0 W : Int) (L m : Nat) (mp : 0<m)
    (layout : W=D0+Int.ofNat (4*L)+1) (aRange : A1≤c.headA)
    (edgeRange : D0≤c.headB∧c.headB≤D0+Int.ofNat (4*L))
    (inside : ∀ i≤6*m,D0≤texWindowTemplateBAddress reverse c.headB i∧texWindowTemplateBAddress reverse c.headB i≤D0+Int.ofNat (4*L))
    (homeChart : ∀ z,A1≤z → z≤c.headA∨z≤A1+Int.ofNat (6*m) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA z)=decide (z=A1))
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (leftChart : ∀ z,c.headB<z → z≤W → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (windowChart : ∀ z,W≤z → z≤W+Int.ofNat (6*m) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (wallChart : ∀ z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (edgeClear : ∀ z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=false)
    (ownsA ownsB writesA writesB : Int → Prop)
    (leaseA : ∀ z,A1≤z → (z≤c.headA∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (stageGrant : ∀ i≤6*m,writesA (A1+Int.ofNat i))
    (leaseB : ∀ z,D0≤z → z≤W+Int.ofNat (6*m) → ownsB z)
    (depositGrant : ∀ i≤6*m,writesB (texWindowTemplateBAddress reverse c.headB i)) :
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
  obtain ⟨midMeasured,midMode,midA,midB,midWord,midOther,midOff,midRaw,midPayload,midProtect,midOffA⟩:=
    texActualMovingWritebackRetainedFirst24Material h0 hN hw ha hA hp hd hh hr hg D E lane reverse c entry A1 D0 W L m mp layout aRange edgeRange inside
      homeChart cap leftChart windowChart edgeClear ownsA ownsB writesA writesB leaseA stageGrant leaseB depositGrant
  let mid:=run p24 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 12 (phaseSpliceOldCfg 6 c))) (1+aPaid+rPaid+(6*m+1+1))
  let u:=phaseSpliceView (0:Fin 2) mid
  have uA:u.headA=A1+Int.ofNat (6*m):=midA
  have uB:u.headB=c.headB:=midB
  have edgeLt:c.headB<W:=by rw [layout]; have h:=edgeRange.2; omega
  have nonneg:(0:Int)≤Int.ofNat (6*m):=Int.ofNat_le.mpr (Nat.zero_le _)
  have wallHi:W≤W+Int.ofNat (6*m):=by omega
  have uPayload(v:Int):stationarySlotPayload (texEpochRecordGuidePos hg) (u.tapeB v)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB v):=midPayload v
  have uLeft(v:Int):texEpochRecordLeftRead hg (u.tapeB v)=texEpochRecordLeftRead hg (c.tapeB v):=by
    unfold texEpochRecordLeftRead
    rw [uPayload v]
  have uWall(v:Int)(lo:W≤v)(hi:v≤W+Int.ofNat (6*m)):edge (u.tapeB v)=decide (v=W+Int.ofNat (6*m)):=by
    have same:edge (u.tapeB v)=edge (c.tapeB v):=by
      unfold edge texEpochLaneGuideRead texEpochRecordGuideRead
      rw [uPayload v]
    exact same.trans (wallChart v lo hi)
  have uOrigin(v:Int):origin (u.tapeA v)=origin (c.tapeA v):=by
    unfold origin texActualRetainedOriginReadMaterial
    have h:=texActualMovingStageObserversHeldMaterial hN hw ha hA hp (u.tapeA v) (c.tapeA v) (midProtect v)
    rw [h.2.1]
  have homeRun:=texOriginalActualRetainedFindsWFromEdge origin windowLeft u rfl A1 W
    (by rw [uA]; omega) (by rw [uB]; exact edgeLt)
    (fun v lo hi=>(uOrigin v).trans (homeChart v lo (Or.inr (uA ▸ hi))))
    (fun v lo hi=>(uLeft v).trans (leftChart v (uB ▸ lo) hi))
    ownsA ownsB (fun v lo hi=>leaseA v lo (Or.inr (uA ▸ hi)))
    (fun v lo hi=>leaseB v (edgeRange.1.trans (uB ▸ lo)) (hi.trans wallHi))
  have homeTime:(u.headA-A1).toNat+1+1+(W-(u.headB+1)).toNat+1=fPaid:=by
    rw [uA,uB]
    have h:A1+Int.ofNat (6*m)-A1=Int.ofNat (6*m):=by omega
    rw [h,show (Int.ofNat (6*m)).toNat=6*m from Int.toNat_natCast (6*m)]
  change ReadOnlyBankRun findW (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 u))
    ((u.headA-A1).toNat+1+1+(W-(u.headB+1)).toNat+1) (5:Fin 6) A1 W ownsA ownsB at homeRun
  rw [homeTime] at homeRun
  let hs:=phaseSpliceView (0:Fin 6) mid
  let hOut:Configuration 6 _ _:=⟨5,u.tapeA,u.tapeB,A1,W⟩
  have homeMeasured:TexOriginalMeasuredWriteBank findW hs fPaid hOut ownsA ownsB:=⟨homeRun.1,homeRun.2.1,homeRun.2.2⟩
  have jm:=texOriginalMeasuredWriteBankAppend p24 findW (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 12 (phaseSpliceOldCfg 6 c)))
    mid (0:Fin 6) hOut (1+aPaid+rPaid+(6*m+1+1)) fPaid (by dsimp [fPaid]; omega) ownsA ownsB midMeasured homeMeasured
  have midStop:mid.state=23:=midMode
  rw [midStop] at jm
  let w:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 24 hOut)
  have wA:w.headA=A1:=rfl
  have wB:w.headB=W:=rfl
  have wRaw:w.tapeB=u.tapeB:=rfl
  have wallRun:=texOriginalRetainedActualParentRight edge w rfl (W+Int.ofNat (6*m))
    (by rw [wB]; exact wallHi)
    (fun v lo hi=>by rw [wB] at lo; rw [wRaw]; exact uWall v lo hi)
    ownsA ownsB (by rw [wA]; exact leaseA A1 le_rfl (Or.inr (by omega)))
    (fun v lo hi=>leaseB v (by rw [wB] at lo; have h: D0≤c.headB:=edgeRange.1; omega) hi)
  have wallEq:wallSeek=texOriginalRetainedSeekParentRight (a:=TexActualSuccessShiftA p a) edge:=rfl
  rw [←wallEq] at wallRun
  have wallTime:((W+Int.ofNat (6*m)-w.headB).toNat+1)=6*m+1:=by
    rw [wB]
    have h:W+Int.ofNat (6*m)-W=Int.ofNat (6*m):=by omega
    rw [h,show (Int.ofNat (6*m)).toNat=6*m from Int.toNat_natCast (6*m)]
  rw [wallTime,wA] at wallRun
  let out:Configuration 2 _ _:=⟨1,w.tapeA,w.tapeB,A1,W+Int.ofNat (6*m)⟩
  have wallMeasured:TexOriginalMeasuredWriteBank wallSeek w (6*m+1) out ownsA ownsB:=⟨wallRun.1,wallRun.2.1,wallRun.2.2⟩
  have full:=texOriginalMeasuredWriteBankAppend p30 wallSeek (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 12 (phaseSpliceOldCfg 6 c))))
    (phaseSpliceNewCfg 24 hOut) (0:Fin 2) out (1+aPaid+rPaid+(6*m+1+1)+fPaid) (6*m+1) (Nat.succ_pos _) ownsA ownsB jm wallMeasured
  rw [show (phaseSpliceNewCfg 24 hOut).state=29 from rfl] at full
  have pose:y=phaseSpliceNewCfg 30 out:=full.atStop
  have tapeA:y.tapeA=u.tapeA:=by rw [pose]; rfl
  have tapeB:y.tapeB=u.tapeB:=by rw [pose]; rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]; exact full
  · rw [pose]; rfl
  · rw [pose]; rfl
  · rw [pose]; rfl
  · intro i hi; rw [tapeB]; exact midWord i hi
  · intro j hj v; rw [tapeB]; exact midOther j hj v
  · intro v away; rw [tapeB]; exact midOff v away
  · intro v; rw [tapeB]; exact midRaw v
  · intro v; rw [tapeB]; exact midPayload v
  · intro v; rw [tapeA]; exact midProtect v
  · intro v away; rw [tapeA]; exact midOffA v away

end TwoTapes.Physical.Preparation
