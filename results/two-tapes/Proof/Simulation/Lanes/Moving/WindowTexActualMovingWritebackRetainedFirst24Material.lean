module
public import WindowTexActualRetainedWholeFieldsMaterial
public import WindowTexOriginalActualRetainedFindsWFromEdge
public import WindowTexOriginalActualRetainedEdgeConsumes
public import WindowTexActualGuidePayloadFromObserversMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- First 24 real states of the moving writeback tail: stamp actual stationary edge, find W, physically capture/rewind/deposit, then consume that same edge. The exact measured bank ends at A1+6m and the stationary edge, with all guide payload restored. -/
theorem texActualMovingWritebackRetainedFirst24Material {p a b k g r : Nat}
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
    let p8:=phaseSpliceTable stamp findW (1:Fin 2) (0:Fin 6)
    let p20:=phaseSpliceTable p8 retained (7:Fin 8) (0:Fin 12)
    let T:=phaseSpliceTable p20 consume (19:Fin 20) (0:Fin 4)
    let seed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 12 (phaseSpliceOldCfg 6 c))
    let H:=D0+Int.ofNat (4*L)
    let aPaid:=(c.headA-A1).toNat+1+1+(W-(c.headB+1)).toNat+1
    let rPaid:=(6*m+1)+(6*m+1)+((6*m+1)+1+((H-c.headB).toNat+1))+(6*m+1)
    let paid:=1+aPaid+rPaid+(6*m+1+1)
    let y:=run T seed paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=23 ∧ y.headA=A1+Int.ofNat (6*m) ∧ y.headB=c.headB ∧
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
    (∀ z,(∀ i≤6*m,z≠A1+Int.ofNat i) → y.tapeA z=c.tapeA z) := by
  intro origin windowLeft edge stamp crossL crossR homeA seekWL findW seekW capture rewind prepare findEdge returnBank prepReturn deposit retained consume p8 p20 T seed H aPaid rPaid paid y
  have highLt:H<W:=by change D0+Int.ofNat (4*L)<W; rw [layout]; omega
  have edgeHi:c.headB≤H:=edgeRange.2
  have edgeLt:c.headB<W:=edgeHi.trans_lt highLt
  have nonneg : (0:Int)≤Int.ofNat (6*m):=Int.ofNat_le.mpr (Nat.zero_le _)
  have wallHi:W≤W+Int.ofNat (6*m):=by omega
  have slotLo(i:Nat):A1≤A1+Int.ofNat i:=by
    have h:(0:Int)≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  have slotHi(i:Nat)(hi:i≤6*m):A1+Int.ofNat i≤A1+Int.ofNat (6*m):=Int.add_le_add_left (Int.ofNat_le.mpr hi) _
  have slotStart(i:Nat):decide (A1+Int.ofNat i=A1)=decide (i=0):=by
    apply decide_eq_decide.mpr
    constructor
    · intro h
      have eq : Int.ofNat i=0:=by omega
      change Int.ofNat i=Int.ofNat 0 at eq
      exact Int.ofNat_inj.mp eq
    · intro h
      subst i
      exact Int.add_zero _
  have zOwn:ownsA c.headA:=leaseA _ aRange (Or.inl le_rfl)
  have bOwn:ownsB c.headB:=leaseB _ edgeRange.1 (edgeLt.le.trans wallHi)
  have edgeGrant:writesB c.headB:=by have h:=depositGrant 0 (Nat.zero_le _); cases reverse <;> simpa [texWindowTemplateBAddress] using h
  obtain ⟨sm,sa,sb,st,marked,sOff,sOther,sLeft,sRaw,sVis⟩:=
    texOriginalActualStationaryEdgeOnePaid D hg true c entry ownsA ownsB writesB zOwn bOwn edgeGrant
  let sStop:=run stamp c 1
  have sMode:sStop.state=1:=sm
  have earlyStamp:∀ t<1,(run stamp c t).state≠sStop.state:=by
    intro t ht
    have eq:t=0:=by omega
    subst t
    change c.state≠sStop.state
    rw [sMode,entry] ; decide
  have smed:TexOriginalMeasuredWriteBank stamp c 1 sStop ownsA ownsB:=⟨earlyStamp,rfl,sVis⟩
  let x:=phaseSpliceView (0:Fin 2) sStop
  have xA:x.headA=c.headA:=sa
  have xB:x.headB=c.headB:=sb
  have xTape:x.tapeA=c.tapeA:=st
  have firstFind:=texOriginalActualRetainedFindsWFromEdge origin windowLeft x rfl A1 W (by rw [xA]; exact aRange) (by rw [xB]; exact edgeLt)
    (fun v lo hi=>by rw [xTape]; exact homeChart v lo (Or.inl (by rw [←xA]; exact hi)))
    (fun v lo hi=>(sLeft v).trans (leftChart v (by rw [←xB]; exact lo) hi))
    ownsA ownsB (fun v lo hi=>leaseA v lo (Or.inl (by rw [←xA]; exact hi)))
    (fun v lo hi=>leaseB v (edgeRange.1.trans (xB ▸ lo)) (hi.trans wallHi))
  rw [xA,xB] at firstFind
  let fOut : Configuration 6 _ _:=⟨5,x.tapeA,x.tapeB,A1,W⟩
  have fMeasured:TexOriginalMeasuredWriteBank findW (phaseSpliceView (0:Fin 6) sStop) aPaid fOut ownsA ownsB:=
    ⟨firstFind.1,firstFind.2.1,firstFind.2.2⟩
  have j1:=texOriginalMeasuredWriteBankAppend stamp findW c sStop (0:Fin 6) fOut 1 aPaid (by dsimp [aPaid]; omega) ownsA ownsB smed fMeasured
  rw [sMode] at j1
  let z:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 2 fOut)
  have zA:z.headA=A1:=rfl
  have zB:z.headB=W:=rfl
  have zTape:z.tapeA=c.tapeA:=xTape
  have eChart(v : Int)(lo:c.headB≤v)(hi:v≤H):edge (z.tapeB v)=decide (v=c.headB):=by
    change texEpochLaneGuideRead D hg (z.tapeB v) (Fin.last k)=_
    by_cases eq:v=c.headB
    · rw [eq]
      have h:texEpochLaneGuideRead D hg (z.tapeB c.headB) (Fin.last k)=true:=marked
      exact h.trans (decide_eq_true_eq.mpr rfl).symm
    · rw [show z.tapeB v=c.tapeB v from sOff v eq,edgeClear v (edgeRange.1.trans lo) hi,decide_eq_false eq]
  obtain ⟨rMeasured,rm,ra,rb,rData,rOther,rGuide,rRaw,_rWriteOff,rOutside,rProtect,_rOtherA,rOutsideA⟩:=
    texActualRetainedWholeFieldsMaterial h0 hN hw ha hA hp hd hh hr E lane hg reverse windowLeft edge z m rfl H c.headB
      (by rw [zB]; exact layout) edgeRange.2
      (by rw [zA,zTape]; exact cap)
      (fun i hi=>by rw [zA,zTape]; exact (homeChart _ (slotLo i) (Or.inr (slotHi i hi))).trans (slotStart i))
      (fun v lo hi=>(sLeft v).trans (windowChart v lo hi)) eChart ownsA ownsB writesA writesB
      (fun i hi=>by rw [zA]; exact ⟨leaseA _ (slotLo i) (Or.inr (slotHi i hi)),stageGrant i hi⟩)
      (fun v lo hi=>leaseB v (edgeRange.1.trans lo) (by rw [zB] at hi; exact hi))
      (fun i hi=>⟨leaseB _ (inside i hi).1 ((inside i hi).2.trans (highLt.le.trans wallHi)),depositGrant i hi⟩)
  let retainedSeed:=phaseSpliceView (0:Fin 12) (phaseSpliceNewCfg 2 fOut)
  let rOut:=run retained retainedSeed rPaid
  have rSeed:phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 z))=retainedSeed:=rfl
  rw [rSeed] at rMeasured rm ra rb rData rOther rGuide rOutside rRaw rProtect rOutsideA
  have mRetained:TexOriginalMeasuredWriteBank retained retainedSeed rPaid rOut ownsA ownsB:=rMeasured
  have j2:=texOriginalMeasuredWriteBankAppend p8 retained (phaseSpliceOldCfg 6 c) (phaseSpliceNewCfg 2 fOut) (0:Fin 12) rOut
    (1+aPaid) rPaid (by dsimp [rPaid]; omega) ownsA ownsB j1 mRetained
  rw [show (phaseSpliceNewCfg 2 fOut).state=7 from rfl] at j2
  let q:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 8 rOut)
  have qGuide(v : Int):stationarySlotPayload (texEpochRecordGuidePos hg) (q.tapeB v)=stationarySlotPayload (texEpochRecordGuidePos hg) (z.tapeB v):=rGuide v
  have qEdge(v : Int)(lo:D0≤v)(hi:v≤H):edge (q.tapeB v)=decide (v=c.headB):=by
    unfold edge texEpochLaneGuideRead texEpochRecordGuideRead
    rw [qGuide v]
    by_cases same:v=c.headB
    · rw [same]
      change texEpochLaneGuideRead D hg (z.tapeB c.headB) (Fin.last k)=_
      have h:texEpochLaneGuideRead D hg (z.tapeB c.headB) (Fin.last k)=true:=marked
      exact h.trans (decide_eq_true_eq.mpr rfl).symm
    · rw [show z.tapeB v=c.tapeB v from sOff v same]
      change texEpochLaneGuideRead D hg (c.tapeB v) (Fin.last k)=_
      rw [edgeClear v lo hi,decide_eq_false same]
  obtain ⟨eEarly,eMode,eA,eB,eTape,eClear,eOff,eOther,eLeft,eRaw,eVisit⟩:=
    texOriginalActualRetainedEdgeConsumes D hg reverse q rfl c.headB D0 H m rb inside qEdge
      ownsA ownsB writesB (mRetained.visits _ le_rfl).1 (fun v lo hi=>leaseB v lo (hi.trans (highLt.le.trans wallHi))) edgeGrant
  let consumed:=run consume (phaseSpliceView (0:Fin 4) (phaseSpliceNewCfg 8 rOut)) (6*m+1+1)
  have consumeMode:consumed.state=3:=eMode
  have eMeasured:TexOriginalMeasuredWriteBank consume (phaseSpliceView (0:Fin 4) (phaseSpliceNewCfg 8 rOut)) (6*m+1+1) consumed ownsA ownsB:=
    ⟨by rw [consumeMode]; exact eEarly,rfl,eVisit⟩
  have j3:=texOriginalMeasuredWriteBankAppend p20 consume (phaseSpliceOldCfg 12 (phaseSpliceOldCfg 6 c))
    (phaseSpliceNewCfg 8 rOut) (0:Fin 4) consumed (1+aPaid+rPaid) (6*m+1+1) (by omega) ownsA ownsB j2 eMeasured
  rw [show (phaseSpliceNewCfg 8 rOut).state=19 from congrArg (phaseSpliceNewMode 8) rm] at j3
  let u:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 20 consumed)
  have uA:u.headA=A1+Int.ofNat (6*m):=eA.trans (ra.trans (congrArg (fun v=>v+Int.ofNat (6*m)) zA))
  have uB:u.headB=c.headB:=eB
  have uProtect(v : Int):texEpochIncomingSlotProtected hp (u.tapeA v)=texEpochIncomingSlotProtected hp (c.tapeA v):=by
    change texEpochIncomingSlotProtected hp (consumed.tapeA v)=_
    have held:consumed.tapeA=q.tapeA:=eTape
    rw [held]
    exact (rProtect v).trans (congrArg (texEpochIncomingSlotProtected hp) (congrFun zTape v))
  have uLeft(v : Int):texEpochRecordLeftRead hg (u.tapeB v)=texEpochRecordLeftRead hg (c.tapeB v):=by
    refine (eLeft v).trans ?_
    unfold texEpochRecordLeftRead
    rw [qGuide v]
    exact sLeft v
  have pose:y=phaseSpliceNewCfg 20 consumed:=j3.atStop
  have uPayload (v:Int):stationarySlotPayload (texEpochRecordGuidePos hg) (u.tapeB v)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB v):=by
    apply texActualGuidePayloadFromObserversMaterial D hg
    · exact uLeft v
    · intro j
      by_cases last:j=Fin.last k
      · subst j
        by_cases same:v=c.headB
        · subst v
          exact (eClear c.headB edgeRange.1 edgeRange.2).trans (edgeClear c.headB edgeRange.1 edgeRange.2).symm
        · have no:u.tapeB v=q.tapeB v:=eOff v same
          rw [no]
          unfold texEpochLaneGuideRead texEpochRecordGuideRead
          rw [qGuide,show z.tapeB v=c.tapeB v from sOff v same]
      · have h:texEpochLaneGuideRead D hg (u.tapeB v) j=texEpochLaneGuideRead D hg (q.tapeB v) j:=eOther v j last
        rw [h]
        unfold texEpochLaneGuideRead texEpochRecordGuideRead
        rw [qGuide]
        exact sOther v j last
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]; exact j3
  · rw [pose]; exact congrArg (phaseSpliceNewMode 20) consumeMode
  · rw [pose]; exact uA
  · rw [pose]; exact uB
  · intro i hi
    rw [pose]
    change texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (u.tapeB (texWindowTemplateBAddress reverse c.headB i))) lane=_
    have h:stationarySlotOld (texEpochRecordGuidePos hg) (u.tapeB (texWindowTemplateBAddress reverse c.headB i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (q.tapeB (texWindowTemplateBAddress reverse c.headB i)):=eRaw _
    rw [h]
    exact (rData i hi).trans (congrArg (fun v=>texActualDetectorRawBLaneWord hp hd hh hr E v lane) (sRaw _))
  · intro j hj v
    rw [pose]
    change texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (u.tapeB v)) j=_
    rw [show stationarySlotOld (texEpochRecordGuidePos hg) (u.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (q.tapeB v) from eRaw v]
    exact (rOther j hj v).trans (congrArg (fun v=>texActualDetectorRawBLaneWord hp hd hh hr E v j) (sRaw v))
  · intro v away
    rw [pose]
    change u.tapeB v=c.tapeB v
    have awayEdge:v≠c.headB:=by have h:=away 0 (Nat.zero_le _); cases reverse <;> simpa [texWindowTemplateBAddress] using h
    exact (eOff v awayEdge).trans ((rOutside v away).trans (sOff v awayEdge))
  · intro v
    rw [pose]
    change texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (u.tapeB v))=_
    rw [show stationarySlotOld (texEpochRecordGuidePos hg) (u.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (q.tapeB v) from eRaw v]
    exact (rRaw v).trans (congrArg (texEpochMirrorRawControl hp hd hh hr) (sRaw v))
  · intro v
    rw [pose]; exact uPayload v
  · intro v
    rw [pose]; exact uProtect v
  · intro v away
    rw [pose]
    change u.tapeA v=c.tapeA v
    have h:u.tapeA=q.tapeA:=eTape
    rw [h]
    exact (rOutsideA v (by rw [zA]; exact away)).trans (congrFun zTape v)

end TwoTapes.Physical.Preparation
