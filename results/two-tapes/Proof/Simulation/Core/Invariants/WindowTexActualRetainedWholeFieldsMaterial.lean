module
public import WindowTexActualRetainedCaptureRewindExteriorMaterial
public import WindowTexOriginalActualRetainedReturnsToAuthoredEdge
public import WindowTexActualEpochInitialWindowDepositSigned
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual full retained W physical writeback with the current
selected physical origin, inclusive cap, and real signed whole-word
deposit. Its literal 12-state bank is capture/rewind (4), read-only
W-left/cross/stationary-edge (6), and signed deposit (2). The output
is the attained raw word, including false-mark glyphs, all protected
mirror fields and all other logical lanes. -/
theorem texActualRetainedWholeFieldsMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r) (reverse : Bool)
    (windowLeft edgeMark : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (m : Nat) (entry : c.state=0) (stationHigh edge : Int)
    (adjacent : c.headB=stationHigh+1) (edgeRange : edge≤stationHigh)
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=6*m))
    (origin : ∀ i≤6*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (windowChart : ∀ z,c.headB≤z→z≤c.headB+Int.ofNat (6*m)→windowLeft (c.tapeB z)=decide (z=c.headB))
    (edgeChart : ∀ z,edge≤z→z≤stationHigh→edgeMark (c.tapeB z)=decide (z=edge))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i≤6*m,ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ z,edge≤z→z≤c.headB+Int.ofNat (6*m) → ownsB z)
    (depositLease : ∀ i≤6*m,ownsB (texActualDetectorCaptureAddress reverse edge i)∧writesB (texActualDetectorCaptureAddress reverse edge i)) :
    let capture:=texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg false texEpochSlotOneWindowCap
    let rewind:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
      (texActualRetainedOriginReadMaterial h0 hN hw ha hA hp) .left .stay false
    let prepare:=phaseSpliceTable capture rewind (1:Fin 2) (0:Fin 2)
    let findW:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) windowLeft
    let cross:=texOriginalActualRetainedLeaveLocalWLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let findEdge:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) edgeMark
    let returnBank:=phaseSpliceTable (phaseSpliceTable findW cross (1:Fin 2) (0:Fin 2)) findEdge
      (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    let prepReturn:=phaseSpliceTable prepare returnBank (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 6)
    let deposit:=texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg reverse
    let T:=phaseSpliceTable prepReturn deposit (phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))) (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let n:=6*m+1
    let returnPaid:=n+1+((stationHigh-edge).toNat+1)
    let paid:=n+n+returnPaid+n
    let y:=run T seed paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧
    y.state=phaseSpliceNewMode 10 (1:Fin 2) ∧ y.headA=c.headA+Int.ofNat (6*m) ∧
    y.headB=texActualDetectorCaptureAddress reverse edge (6*m) ∧
    (∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (texActualDetectorCaptureAddress reverse edge i))) lane=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) lane) ∧
    (∀ j≠lane,∀ z,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) j=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) j) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,¬writesB z→y.tapeB z=c.tapeB z) ∧
    (∀ z,(∀ i≤6*m,z≠texActualDetectorCaptureAddress reverse edge i)→y.tapeB z=c.tapeB z) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ z,(∀ i≤6*m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) := by
  intro capture rewind prepare findW cross findEdge returnBank prepReturn deposit T seed n returnPaid paid y
  have bOwn (i : Nat) (hi : i≤6*m) : ownsB (c.headB+Int.ofNat i) := by
    have h : Int.ofNat i≤Int.ofNat (6*m) := Int.ofNat_le.mpr hi
    have nn : (0:Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le i)
    exact leaseB _ (by omega) (by omega)
  obtain ⟨measuredC,hitC,aC,bC,rawC,data,capC,protectC,otherC,outsideC⟩ :=
    texActualRetainedCaptureRewindExteriorMaterial h0 hN hw ha hA hp hd hh hr E lane hg c m entry cap origin
      ownsA ownsB writesA leaseA bOwn
  let cStop:=run prepare (phaseSpliceOldCfg 2 c) (n+n)
  have cMode : cStop.state=phaseSpliceNewMode 2 (1:Fin 2) := hitC
  let x:=phaseSpliceView (0:Fin 2) cStop
  have xB : x.headB=c.headB+Int.ofNat (6*m) := bC
  have xA : x.headA=c.headA := aC
  have xRaw : x.tapeB=c.tapeB := rawC
  have wChart (v : Int) (lo : c.headB≤v) (hi : v≤x.headB) : windowLeft (x.tapeB v)=decide (v=c.headB) := by
    rw [xRaw]
    exact windowChart v lo (by rw [←xB]; exact hi)
  have eChart (v : Int) (lo : edge≤v) (hi : v≤stationHigh) : edgeMark (x.tapeB v)=decide (v=edge) := by
    rw [xRaw]
    exact edgeChart v lo hi
  have route:=texOriginalActualRetainedReturnsToAuthoredEdge windowLeft edgeMark x rfl c.headB stationHigh edge adjacent
    (by
      rw [xB]
      have nn : (0:Int)≤Int.ofNat (6*m) := Int.ofNat_le.mpr (Nat.zero_le _)
      omega)
    edgeRange wChart eChart ownsA ownsB (by
      rw [xA]
      have h:=(leaseA 0 (Nat.zero_le _)).1
      have rawZero : c.headA+Int.ofNat 0=c.headA := Int.add_zero _
      rw [rawZero] at h
      exact h)
    (fun v lo hi=>leaseB v lo (by rw [←xB]; exact hi))
  have rc : (x.headB-c.headB).toNat+1+1+((stationHigh-edge).toNat+1)=returnPaid := by
    rw [xB]
    have eq : c.headB+Int.ofNat (6*m)-c.headB=Int.ofNat (6*m) := by omega
    rw [eq,show (Int.ofNat (6*m)).toNat=6*m from Int.toNat_natCast (6*m)]
  change ReadOnlyBankRun returnBank (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 x))
    ((x.headB-c.headB).toNat+1+1+((stationHigh-edge).toNat+1)) (phaseSpliceNewMode 4 (1:Fin 2)) x.headA edge ownsA ownsB at route
  rw [rc] at route
  let eStop:=run returnBank (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 x)) returnPaid
  have eEnd : eStop=⟨phaseSpliceNewMode 4 (1:Fin 2),x.tapeA,x.tapeB,x.headA,edge⟩ := route.2.1
  have measuredE : TexOriginalMeasuredWriteBank returnBank (phaseSpliceView (0:Fin 6) cStop) returnPaid eStop ownsA ownsB := by
    refine ⟨?_,rfl,route.2.2⟩
    rw [eEnd]
    exact route.1
  have jointCE:=texOriginalMeasuredWriteBankAppend prepare returnBank (phaseSpliceOldCfg 2 c) cStop (0:Fin 6) eStop
    (n+n) returnPaid (by dsimp [returnPaid]; omega) ownsA ownsB measuredC measuredE
  rw [cMode] at jointCE
  let v:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 4 eStop)
  have vA : v.headA=c.headA := by
    change eStop.headA=c.headA
    rw [eEnd]
    exact xA
  have vB : v.headB=edge := by
    change eStop.headB=edge
    rw [eEnd]
  have vTape : v.tapeA=cStop.tapeA := congrArg Configuration.tapeA eEnd
  have vRaw : v.tapeB=c.tapeB := by
    change eStop.tapeB=c.tapeB
    rw [eEnd]
    exact xRaw
  have vCap (i : Nat) (hi : i≤6*m) :
      texEpochSlotOneWindowCap (v.tapeA (v.headA+Int.ofNat i))=decide (i=6*m) := by
    rw [vA,vTape]
    exact capC i hi
  have vLeaseA (i : Nat) (hi : i≤6*m) : ownsA (v.headA+Int.ofNat i) := by rw [vA]; exact (leaseA i hi).1
  let depositWrites:=fun z=>writesB z ∧ ∃ i≤6*m,z=texActualDetectorCaptureAddress reverse edge i
  have vLeaseB (i : Nat) (hi : i≤6*m) : ownsB (texActualDetectorCaptureAddress reverse v.headB i)∧depositWrites (texActualDetectorCaptureAddress reverse v.headB i) := by
    rw [vB]
    exact ⟨(depositLease i hi).1,(depositLease i hi).2,i,hi,rfl⟩
  obtain ⟨earlyD,hitD,aD,bD,heldD,written,visitsD,guideD,mirrorD,otherD,outsideD⟩ :=
    texEpochActualInitialWindowDepositSigned hp hd hh hr E lane hg reverse v m rfl vCap ownsA ownsB depositWrites vLeaseA vLeaseB
  let finish:=run deposit v n
  have finishState : finish.state=1 := hitD
  have measuredD : TexOriginalMeasuredWriteBank deposit v n finish ownsA ownsB :=
    ⟨by rw [finishState]; intro t ht; rw [earlyD t ht]; decide,rfl,visitsD⟩
  have full:=texOriginalMeasuredWriteBankAppend prepReturn deposit (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    (phaseSpliceNewCfg 4 eStop) (0:Fin 2) finish (n+n+returnPaid) n (Nat.succ_pos _)
    ownsA ownsB jointCE measuredD
  have modeE : (phaseSpliceNewCfg 4 eStop).state=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2)) :=
    congrArg (fun z=>(phaseSpliceNewCfg 4 z).state) eEnd
  rw [modeE] at full
  have atEnd : y=phaseSpliceNewCfg 10 finish := full.atStop
  have aHeld:finish.tapeA=cStop.tapeA:=heldD.trans vTape
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [atEnd]
    exact full
  · rw [atEnd]
    exact congrArg (phaseSpliceNewMode 10) finishState
  · rw [atEnd]
    change finish.headA=c.headA+Int.ofNat (6*m)
    exact aD.trans (congrArg (fun z=>z+Int.ofNat (6*m)) vA)
  · rw [atEnd]
    change finish.headB=texActualDetectorCaptureAddress reverse edge (6*m)
    exact bD.trans (congrArg (fun z=>texActualDetectorCaptureAddress reverse z (6*m)) vB)
  · intro i hi
    rw [atEnd]
    change texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (finish.tapeB (texActualDetectorCaptureAddress reverse edge i))) lane=_
    have h:=written i hi
    change texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (finish.tapeB (texActualDetectorCaptureAddress reverse v.headB i))) lane=
      texEpochIncomingSlotDatum hp E (v.tapeA (v.headA+Int.ofNat i)) lane at h
    rw [vA,vB,vTape] at h
    exact h.trans (data i hi)
  · intro j hj z
    rw [atEnd]
    exact (otherD j hj n z).trans (by rw [vRaw])
  · intro z
    rw [atEnd]
    exact (guideD n z).trans (by rw [vRaw])
  · intro z
    rw [atEnd]
    exact (mirrorD n z).trans (by rw [vRaw])
  · intro z hz
    rw [atEnd]
    exact (outsideD n le_rfl z (fun h=>hz h.1)).trans (by rw [vRaw])
  · intro z away
    rw [atEnd]
    exact (outsideD n le_rfl z (fun h=>by obtain ⟨_,i,hi,eq⟩:=h; exact away i hi eq)).trans (by rw [vRaw])
  · intro z
    rw [atEnd]
    change texEpochIncomingSlotProtected hp (finish.tapeA z)=_
    rw [aHeld]
    exact protectC z
  · intro j hj z
    rw [atEnd]
    change texEpochIncomingSlotDatum hp E (finish.tapeA z) j=_
    rw [aHeld]
    exact otherC j hj z
  · intro z away
    rw [atEnd]
    change finish.tapeA z=_
    rw [aHeld]
    exact outsideC z away

end TwoTapes.Physical.Preparation
