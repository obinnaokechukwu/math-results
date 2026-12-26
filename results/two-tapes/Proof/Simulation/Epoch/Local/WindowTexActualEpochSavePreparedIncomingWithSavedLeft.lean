module
public import WindowTexActualEpochSaveIncomingLane
public import WindowTexActualEpochIncomingSlotLens
public import WindowTexActualSavedBandInletMeasured
public import WindowTexActualSavedEntrySpliceEchoMaterial
public import WindowTexOriginalActualSavedLeftPaid
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- At the actual saved-strip inlet, pay one genuine row to author
the shared temporary left marker. The selected writer then holds
the complete outer guide at every tick, so subsequent lane shifts
can find S. Retirement is deliberately not part of this saver. -/
theorem texEpochActualSavePreparedIncomingWithSavedLeft {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (D : (Fin (k+1)→Bool)≃Fin r) (gr : 0<r)
    (lo hi : Fin (2*TexOriginalDirectDonorA p h)→Bool) (filler : Fin g)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b)))
    (m used : Nat) (W : Int) (mp : 0<m) (fit : used≤m) (entry : c.state=0)
    (atWall : c.headB=W+Int.ofNat (6*m))
    (chart : ∀ i<m,let x:=c.tapeA (c.headA+Int.ofNat i)
      lo x=decide (i=0) ∧ hi x=decide (i+1=m) ∧
      (texEpochIncomingSlotDatum hp E x lane).2=decide (i<used))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (walk : ∀ i≤m+1,ownsB (c.headB+Int.ofNat i))
    (save : ∀ i<m,ownsB (W+Int.ofNat (7*m+1)+Int.ofNat i) ∧
      writesB (W+Int.ofNat (7*m+1)+Int.ofNat i)) :
    let first:=signedRulerSweepPair lo hi .right .stay true false
    let one:=signedRulerDriveTable (fun (_:Fin (2*TexOriginalDirectDonorA p h))=>true) .stay .right true
    let inlet:=phaseSpliceTable first one (3:Fin 4) (0:Fin 2)
    let input:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
    let marker:=texOriginalActualSavedLeftRows (a:=2*TexOriginalDirectDonorA p h) (b:=TexOriginalSharedFrameB p b) gr true
    let raw:=texOriginalSaveIncomingLaneTable hp hd hh hr E lane
      (fun w=>(texEpochIncomingSlotDatum hp E w lane).1)
      (fun w=>(texEpochIncomingSlotDatum hp E w lane).2) hi filler
    let writer:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos gr) raw
    let follow:=phaseSpliceTable marker writer (1:Fin 2) (0:Fin 2)
    let T:=phaseSpliceTable inlet follow (5:Fin 6) (0:Fin 4)
    let seed:=phaseSpliceOldCfg 4 input
    let cut:=m+m+1
    let paid:=cut+(1+m)
    let y:=run T seed paid
    let S:=W+Int.ofNat (7*m+1)
    let field:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos gr) w) j
    TexEpochMeasuredBankCut T seed paid (9:Fin 10) ownsA ownsB ∧
    y.headA=c.headA+Int.ofNat (m-1) ∧ y.headB=S+Int.ofNat (m-1) ∧ y.tapeA=c.tapeA ∧
    texEpochRecordLeftRead gr (y.tapeB S)=true ∧
    (∀ i<m,field (y.tapeB (S+Int.ofNat i)) lane=
      (if i<used then (texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) lane).1 else filler,decide (i<used))) ∧
    (∀ j≠lane,∀ z,field (y.tapeB z) j=field (c.tapeB z) j) ∧
    (∀ z,∀ j,texEpochLaneGuideRead D gr (y.tapeB z) j=texEpochLaneGuideRead D gr (c.tapeB z) j) ∧
    (∀ z,z≠S→texEpochRecordLeftRead gr (y.tapeB z)=texEpochRecordLeftRead gr (c.tapeB z)) ∧
    (∀ t≤paid,∀ z,(∀ i<m,z≠S+Int.ofNat i)→(run T seed t).tapeB z=c.tapeB z) ∧
    (∀ addr,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos gr) (y.tapeB addr))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos gr) (c.tapeB addr))) := by
  intro first one inlet input marker raw writer follow T seed cut paid y S field
  have pure:=texActualSavedBandInletMeasured lo hi c m W mp entry
    atWall (fun i h=>⟨(chart i h).1,(chart i h).2.1⟩) ownsA ownsB leaseA walk
  have firstCut : TexEpochMeasuredBankCut inlet input cut 5 ownsA ownsB :=
    ⟨pure.1,congrArg Configuration.state pure.2.1,pure.2.2⟩
  let x := phaseSpliceView (0:Fin 2) (run inlet input cut)
  have inode : run inlet input cut=⟨5,c.tapeA,c.tapeB,c.headA,S⟩ := pure.2.1
  have xa : x.headA=c.headA := by
    change (run inlet input cut).headA=_
    rw [inode]
  have xb : x.headB=S := by
    change (run inlet input cut).headB=_
    rw [inode]
  have xt : x.tapeA=c.tapeA := by
    change (run inlet input cut).tapeA=_
    rw [inode]
  have xu : x.tapeB=c.tapeB := by
    change (run inlet input cut).tapeB=_
    rw [inode]
  have ownA : ownsA x.headA := by rw [xa]; simpa using leaseA 0 mp
  have ownB : ownsB x.headB := by
    rw [xb]
    have h : ownsB (S+0) := (save 0 mp).1
    simpa only [Int.add_zero] using h
  have grant : writesB x.headB := by
    rw [xb]
    have h : writesB (S+0) := (save 0 mp).2
    simpa only [Int.add_zero] using h
  obtain ⟨state,ma,mb,mt,left,outside,guide,old,visits,_paidGrant⟩:=
    texOriginalActualSavedLeftPaid D gr true x rfl W m xb ownsA ownsB writesB ownA ownB grant
  have markerCut : TexEpochMeasuredBankCut marker x 1 1 ownsA ownsB := by
    refine ⟨?_,state,visits⟩
    intro t ht bad
    have eq:t=0 := by omega
    subst t
    exact (by decide : (0:Fin 2)≠1) bad
  let z:=phaseSpliceView (0:Fin 2) (run marker x 1)
  have za : z.headA=c.headA := ma.trans xa
  have zb : z.headB=S := mb.trans xb
  have zt : z.tapeA=c.tapeA := mt.trans xt
  have zChart (i : Nat) (hiI : i<m) : let x:=z.tapeA (z.headA+Int.ofNat i)
      (texEpochIncomingSlotDatum hp E x lane).2=decide (i<used) ∧ hi x=decide (i+1=m) := by
    rw [za,zt]; exact ⟨(chart i hiI).2.2,(chart i hiI).2.1⟩
  have zaLease (i : Nat) (hiI : i<m) : ownsA (z.headA+Int.ofNat i) := by rw [za]; exact leaseA i hiI
  have zbLease (i : Nat) (hiI : i<m) : ownsB (z.headB+Int.ofNat i) ∧ writesB (z.headB+Int.ofNat i) := by
    rw [zb]; exact save i hiI
  obtain ⟨before,stop,wa,wb,wt,ink,other,wvis,wout,wraw⟩:=
    texEpochActualSaveIncomingLane hp hd hh hr E lane gr
      (fun w=>(texEpochIncomingSlotDatum hp E w lane).1)
      (fun w=>(texEpochIncomingSlotDatum hp E w lane).2) hi filler
      z m used mp fit rfl zChart ownsA ownsB writesB zaLease zbLease
  have writerCut : TexEpochMeasuredBankCut writer z m 1 ownsA ownsB :=
    ⟨fun t ht bad=>by rw [before t ht] at bad; exact (by decide : (0:Fin 2)≠1) bad,stop,wvis⟩
  obtain ⟨secondCut,secondEnd⟩:=texEpochMeasuredBankAppend marker writer x 1 m (1:Fin 2) (0:Fin 2) (1:Fin 2)
    ownsA ownsB markerCut writerCut mp
  have nextSeed : phaseSpliceView (0:Fin 4) (run inlet input cut)=phaseSpliceOldCfg 2 x := rfl
  have second : TexEpochMeasuredBankCut follow (phaseSpliceView (0:Fin 4) (run inlet input cut)) (1+m) 3 ownsA ownsB := by
    rw [nextSeed]; exact secondCut
  obtain ⟨whole,final⟩:=texEpochMeasuredBankAppend inlet follow input cut (1+m) (5:Fin 6) (0:Fin 4) (3:Fin 4)
    ownsA ownsB firstCut second (by omega)
  have finalExact : y=phaseSpliceNewCfg 6 (phaseSpliceNewCfg 2 (run writer z m)) := by
    rw [show y=run T seed paid from rfl,final,nextSeed,secondEnd]
  have payload (t : Nat) (addr : Int) :
      stationarySlotPayload (texEpochRecordGuidePos gr) ((run writer z t).tapeB addr)=
      stationarySlotPayload (texEpochRecordGuidePos gr) (z.tapeB addr) :=
    (texOriginalFixedGuidePlaneOldRun (texEpochRecordGuidePos gr) raw z t).2 addr
  have allEcho : TexRepaintRowCustody (fun w : Fin (2*TexOriginalDirectDonorA p h)=>w) inlet :=
    texRepaintSpliceRowCustody _ first one (3:Fin 4) (0:Fin 2)
      (texActualSignedPairEcho lo hi .right .stay true false)
      (texActualSignedDriveEcho (fun (_:Fin (2*TexOriginalDirectDonorA p h))=>true) .stay .right true)
  have j0:=runPhaseSpliceAtFirst inlet follow (5:Fin 6) (0:Fin 4) input cut firstCut.hit firstCut.first
  have j1:=runPhaseSpliceAtFirst marker writer (1:Fin 2) (0:Fin 2) x 1 markerCut.hit markerCut.first
  refine ⟨whole,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [finalExact]; exact wa.trans (congrArg (fun v=>v+Int.ofNat (m-1)) za)
  · rw [finalExact]; exact wb.trans (congrArg (fun v=>v+Int.ofNat (m-1)) zb)
  · rw [finalExact]; exact wt.trans zt
  · rw [finalExact]
    change texEpochRecordLeftRead gr ((run writer z m).tapeB S)=true
    unfold texEpochRecordLeftRead
    rw [payload]; exact left
  · intro i hiI
    rw [finalExact]
    change field ((run writer z m).tapeB (S+Int.ofNat i)) lane=_
    have given := ink i hiI
    change field ((run writer z m).tapeB (z.headB+Int.ofNat i)) lane=
      (if i<used then (texEpochIncomingSlotDatum hp E (z.tapeA (z.headA+Int.ofNat i)) lane).1 else filler,decide (i<used)) at given
    rw [za,zb,zt] at given
    exact given
  · intro j ne addr
    rw [finalExact]
    change field ((run writer z m).tapeB addr) j=field (c.tapeB addr) j
    have given : field ((run writer z m).tapeB addr) j=field (z.tapeB addr) j := other j ne addr
    have held : stationarySlotOld (texEpochRecordGuidePos gr) (z.tapeB addr)=
      stationarySlotOld (texEpochRecordGuidePos gr) (c.tapeB addr) :=
      (old addr).trans (congrArg (stationarySlotOld (texEpochRecordGuidePos gr)) (congrFun xu addr))
    exact given.trans (congrArg (fun w=>texActualDetectorRawBLaneWord hp hd hh hr E w j) held)
  · intro addr j; rw [finalExact]
    change texEpochLaneGuideRead D gr ((run writer z m).tapeB addr) j=_
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [payload]
    exact (guide addr j).trans (congrArg (fun w=>texEpochLaneGuideRead D gr w j) (congrFun xu addr))
  · intro addr ne; rw [finalExact]
    change texEpochRecordLeftRead gr ((run writer z m).tapeB addr)=_
    unfold texEpochRecordLeftRead
    have zOutside : z.tapeB addr=x.tapeB addr := outside addr ne
    rw [payload,zOutside,xu]
  · intro t ht addr off
    by_cases prior : t≤cut
    · rw [j0.1 t prior]
      exact congrFun (texRepaintRunAllPrefixCustody _ inlet allEcho input t).2 addr
    · let u:=t-cut-1
      have clock : t=cut+(u+1) := by dsimp [u]; omega
      rw [clock,j0.2 u,nextSeed]
      change (run follow (phaseSpliceOldCfg 2 x) (u+1)).tapeB addr=c.tapeB addr
      have offS : addr≠S := by
        intro h
        apply off 0 mp
        change addr=S+0
        rw [Int.add_zero]
        exact h
      by_cases early : u+1≤1
      · have eq : u=0 := by omega
        rw [eq,j1.1 1 le_rfl]
        exact (outside addr offS).trans (congrFun xu addr)
      · have pos : 0<u := by omega
        have e : u+1=1+((u-1)+1) := by omega
        rw [e,j1.2 (u-1)]
        have off' (i : Nat) (hi : i<m) : addr≠z.headB+Int.ofNat i := by rw [zb]; exact off i hi
        exact (wout ((u-1)+1) (by dsimp [u,paid] at *; omega) addr off').trans ((outside addr offS).trans (congrFun xu addr))

  · intro addr
    rw [finalExact]
    change texEpochMirrorRawControl hp hd hh hr
      (stationarySlotOld (texEpochRecordGuidePos gr) ((run writer z m).tapeB addr))=_
    have held : stationarySlotOld (texEpochRecordGuidePos gr) (z.tapeB addr)=
      stationarySlotOld (texEpochRecordGuidePos gr) (c.tapeB addr) :=
      (old addr).trans (congrArg (stationarySlotOld (texEpochRecordGuidePos gr)) (congrFun xu addr))
    exact (wraw addr).trans (congrArg (texEpochMirrorRawControl hp hd hh hr) held)

end TwoTapes.Physical.Preparation
