module
public import WindowTexActualEpochStationaryRightSeekMaterial
public import WindowTexActualEpochClearSelectedStationaryGuide
public import WindowTexActualSelectedInitialSlotStageRewindMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual fixed clear from the current (possibly one-past)
stationary incoming source. Seek the true stationary right
guide, clear selected stationary scratch writeback flags all
the way to D, and restore the actual parent A1 origin. -/
def texActualSelectedClearStationaryAndReturnA1TableMaterial {p a b k r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k) :
    Table 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b) :=
  let seek:=texEpochActualBRightSeekTable (a:=TexActualSuccessShiftA p a)
    (fun w : Fin (TexEpochRecordGuideSize r*b)=>texEpochLaneGuideRead D hg w (Fin.last k))
  let clear:=texEpochClearSelectedStationaryGuideTable (a:=TexActualSuccessShiftA p a) (b:=b) D hg lane
  let origin:=fun w=>texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp w
  let rewind:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) origin .left .stay false
  let A:=phaseSpliceTable seek clear (1:Fin 2) (0:Fin 2)
  phaseSpliceTable A rewind (3:Fin 4) (0:Fin 2)

/-- Genuine same-run independent writeback-flag clear including
zero incoming length. Real full stationary interval is scanned,
other logical guides and all original record data are held,
and both heads return to actual A1/D. No marked source byte
is changed, and no use is made of a potentially stale A long
ruler. -/
theorem texActualSelectedClearStationaryAndReturnA1MeasuredMaterial {p a b k r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (A1 S : Int) (L j spanA : Nat) (hj : j≤4*L) (entry : c.state=0)
    (atB : c.headB=S+Int.ofNat j) (atA : c.headA=A1+Int.ofNat spanA)
    (rightChart : ∀ i≤4*L,texEpochLaneGuideRead D hg (c.tapeB (S+Int.ofNat i)) (Fin.last k)=decide (i=4*L))
    (leftChart : ∀ i≤4*L,texEpochRecordLeftRead hg (c.tapeB (S+Int.ofNat i))=decide (i=0))
    (originChart : ∀ i≤spanA,texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int → Prop)
    (leaseA : ∀ i≤spanA,ownsA (A1+Int.ofNat i))
    (leaseB : ∀ i≤4*L,ownsB (S+Int.ofNat i) ∧ writesB (S+Int.ofNat i)) :
    let T:=texActualSelectedClearStationaryAndReturnA1TableMaterial (b:=b) h0 hN hw ha hA hp D hg lane
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
    let paid:=(4*L-j+1)+(4*L+1)+(spanA+1)
    let R:=run T seed
    let y:=R paid
    TexEpochMeasuredBankCut T seed paid 5 ownsA ownsB ∧ y.headA=A1 ∧ y.headB=S ∧ y.tapeA=c.tapeA ∧
    (∀ i≤4*L,texEpochLaneGuideRead D hg (y.tapeB (S+Int.ofNat i)) lane.castSucc=false) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ k : Fin (k+1),k≠lane.castSucc → texEpochLaneGuideRead D hg (y.tapeB z) k=texEpochLaneGuideRead D hg (c.tapeB z) k) ∧
    (∀ z,(∀ i≤4*L,z≠S+Int.ofNat i) → y.tapeB z=c.tapeB z) := by
  intro T seed paid R y
  let seek:=texEpochActualBRightSeekTable (a:=TexActualSuccessShiftA p a)
    (fun w : Fin (TexEpochRecordGuideSize r*b)=>texEpochLaneGuideRead D hg w (Fin.last k))
  let clear:=texEpochClearSelectedStationaryGuideTable (a:=TexActualSuccessShiftA p a) (b:=b) D hg lane
  let origin:=fun w=>texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp w
  let rewind:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) origin .left .stay false
  let firstPaid:=4*L-j+1
  let secondPaid:=4*L+1
  let thirdPaid:=spanA+1
  let v:=run seek c firstPaid
  have park : ownsA c.headA := by rw [atA]; exact leaseA _ (Nat.le_refl _)
  have first:=texEpochActualStationaryRightSeek D hg c S L j entry hj atB rightChart ownsA ownsB park
    (fun i hi=>(leaseB i hi).1)
  have cut1 : TexEpochMeasuredBankCut seek c firstPaid 1 ownsA ownsB :=
    ⟨first.1,congrArg Configuration.state first.2.1,first.2.2⟩
  let clearIn:=phaseSpliceView (0:Fin 2) v
  have clearInPose : clearIn=⟨0,c.tapeA,c.tapeB,c.headA,S+Int.ofNat (4*L)⟩ := by
    unfold clearIn v firstPaid
    rw [first.2.1]
    rfl
  have address (i : Nat) (hi : i≤4*L) : clearIn.headB-Int.ofNat i=S+Int.ofNat (4*L-i) := by
    rw [clearInPose]
    simp only [Int.ofNat_eq_natCast]
    omega
  have clearChart (i : Nat) (hi : i≤4*L) :
      texEpochRecordLeftRead hg (clearIn.tapeB (clearIn.headB-Int.ofNat i))=decide (i=4*L) := by
    rw [address i hi]
    rw [clearInPose]
    exact (leftChart _ (Nat.sub_le _ _)).trans (decide_eq_decide.mpr (by omega))
  let actualWrites:=fun z : Int=>writesB z ∧ ∃ i≤4*L,z=S+Int.ofNat i
  have clearLease (i : Nat) (hi : i≤4*L) : ownsB (clearIn.headB-Int.ofNat i) ∧ actualWrites (clearIn.headB-Int.ofNat i) := by
    rw [address i hi]
    exact ⟨(leaseB _ (Nat.sub_le _ _)).1,(leaseB _ (Nat.sub_le _ _)).2,⟨_,Nat.sub_le _ _,rfl⟩⟩
  let clearOut:=run clear clearIn secondPaid
  obtain ⟨early,hit,clearA,clearB,visits,held,clean,outside⟩:=
    texEpochActuallyClearsSelectedStationaryGuide D hg lane clearIn L rfl clearChart ownsA ownsB actualWrites
      (by rw [clearInPose]; exact park) clearLease
  have cut2 : TexEpochMeasuredBankCut clear clearIn secondPaid 1 ownsA ownsB :=
    ⟨fun t ht bad=>by rw [early t ht] at bad; exact (by decide : (0:Fin 2)≠1) bad,hit,fun t ht=>⟨(visits t ht).2.1,(visits t ht).2.2⟩⟩
  let A:=phaseSpliceTable seek clear (1:Fin 2) (0:Fin 2)
  let aSeed:=phaseSpliceOldCfg 2 c
  let aPaid:=firstPaid+secondPaid
  let aOut:=run A aSeed aPaid
  obtain ⟨cutA,endA⟩:=texEpochMeasuredBankAppend seek clear c firstPaid secondPaid (1:Fin 2) 0 1
    ownsA ownsB cut1 cut2 (by dsimp [secondPaid]; omega)
  have aPose : aOut=⟨3,c.tapeA,clearOut.tapeB,c.headA,S⟩ := by
    change run A aSeed aPaid=_
    rw [endA]
    change (⟨phaseSpliceNewMode 2 clearOut.state,clearOut.tapeA,clearOut.tapeB,clearOut.headA,clearOut.headB⟩ : Configuration 4 _ _)=_
    rw [hit,(visits secondPaid (Nat.le_refl _)).1,clearA,clearB,clearInPose]
    have z : S+Int.ofNat (4*L)-Int.ofNat (4*L)=S := by omega
    rw [z]
    rfl
  let r1:=phaseSpliceView (0:Fin 2) aOut
  have rewindOrigin (i : Nat) (hi : i≤spanA) : origin (r1.tapeA (A1+Int.ofNat i))=decide (i=0) := by
    change origin (aOut.tapeA (A1+Int.ofNat i))=_
    rw [aPose]
    exact originChart i hi
  have rPose : r1.headA=A1+Int.ofNat spanA := (congrArg Configuration.headA aPose).trans atA
  have rPark : ownsB r1.headB := by
    change ownsB aOut.headB
    rw [aPose]
    simpa using (leaseB 0 (Nat.zero_le _)).1
  have last:=texActualSelectedInitialSlotStageRewindMaterial h0 hN hw ha hA hp r1 A1 spanA rfl rPose
    rewindOrigin ownsA ownsB leaseA rPark
  have cut3 : TexEpochMeasuredBankCut rewind r1 thirdPaid 1 ownsA ownsB :=
    ⟨last.1,congrArg Configuration.state last.2.1,last.2.2⟩
  obtain ⟨whole,finished⟩:=texEpochMeasuredBankAppend A rewind aSeed aPaid thirdPaid (3:Fin 4) 0 1
    ownsA ownsB cutA cut3 (by dsimp [thirdPaid]; omega)
  have pose : y=⟨5,c.tapeA,clearOut.tapeB,A1,S⟩ := by
    change run (phaseSpliceTable A rewind (3:Fin 4) (0:Fin 2)) (phaseSpliceOldCfg 2 aSeed) (aPaid+thirdPaid)=_
    rw [finished,last.2.1]
    change (⟨5,aOut.tapeA,aOut.tapeB,A1,aOut.headB⟩ : Configuration 6 _ _)=_
    rw [aPose]
  refine ⟨whole,congrArg Configuration.headA pose,congrArg Configuration.headB pose,
    congrArg Configuration.tapeA pose,?_,?_,?_⟩
  · intro i hi
    rw [pose]
    have h:=clean (4*L-i) (Nat.sub_le _ _)
    rw [address _ (Nat.sub_le _ _)] at h
    have eq : 4*L-(4*L-i)=i := by omega
    rw [eq] at h
    exact h
  · intro z
    rw [pose]
    have h:=held secondPaid (Nat.le_refl _) z
    have sameB : clearIn.tapeB=c.tapeB := by rw [clearInPose]
    rw [sameB] at h
    exact h
  · intro z away
    rw [pose]
    have h:=outside secondPaid (Nat.le_refl _) z (fun h=>by obtain ⟨i,hi,eq⟩:=h.2; exact away i hi eq)
    have sameB : clearIn.tapeB=c.tapeB := by rw [clearInPose]
    rw [sameB] at h
    exact h

end TwoTapes.Physical.Preparation
