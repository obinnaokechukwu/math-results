module
public import WindowTexActualRootOriginScratchPrepareMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal 38-mode physical scratch origin preparation. -/
def texActualRootOriginScratchPrepareTableMaterial {a b : Nat} (low high : Fin b→Bool) : Table 38 (2*a) b :=
  let put0:=texActualRootOriginTagPutMaterial (a:=a) 0
  let put1:=texActualRootOriginTagPutMaterial (a:=a) 1
  let H:=texActualRootAWriteFoldBankMaterial low high put0 3
  let C:=phaseSpliceTable H.table (texActualRootAStationaryWriterTableMaterial (b:=b) put0) H.stop 0
  let F:=texActualRootLeftMeterFoldBankMaterial (a:=2*a) low high [false,true]
  let U:=phaseSpliceTable C F.table (phaseSpliceNewMode H.count 1) (0:Fin 10)
  let W:=texActualRootAStationaryWriterTableMaterial (b:=b) put1
  let V:=phaseSpliceTable W F.table 1 (0:Fin 10)
  phaseSpliceTable U V (phaseSpliceNewMode (H.count+2) F.stop) (0:Fin 12)

theorem texActualRootOriginScratchNamedMaterial {a b : Nat}
    (low high : Fin b→Bool) (c : Configuration 2 (2*a) b)
    (N : Nat) (positive : 0<N) (entry : c.state=0) (leftPose : c.headA=(-3:Int)*Int.ofNat N)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualRootOriginScratchPrepareTableMaterial (a:=a) low high
    let seed:=phaseSpliceView (0:Fin 38) c
    let paid:=(6*N+1)+4*N+(1+4*N)
    let out:=run T seed paid
    let two : 0<2:=by decide
    TexEpochMeasuredBankCut T seed paid 37 ownsA ownsB ∧
    out.headA=(-3:Int)*Int.ofNat N ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    (∀ z,stationarySlotOld two (out.tapeA z)=stationarySlotOld two (c.tapeA z)) ∧
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
      stationarySlotPayload two (out.tapeA z)=(if z=0 then (1:Fin 2) else 0)) ∧ paid=14*N+2 :=by
  intro T seed paid out two
  let H:=texActualRootAWriteFoldBankMaterial low high (texActualRootOriginTagPutMaterial (a:=a) 0) 3
  let F:=texActualRootLeftMeterFoldBankMaterial (a:=2*a) low high [false,true]
  let rawSeed:=phaseSpliceOldCfg 12 (phaseSpliceOldCfg F.count (phaseSpliceOldCfg 2 (H.enter c)))
  have eq : rawSeed=seed:=by
    change (⟨phaseSpliceOldMode 12 (phaseSpliceOldMode 10 (phaseSpliceOldMode 2
      (phaseSpliceOldMode 4 (phaseSpliceOldMode 4 (phaseSpliceOldMode 4 c.state))))),c.tapeA,c.tapeB,c.headA,c.headB⟩ :
      Configuration 38 (2*a) b)=_
    rw [entry]; rfl
  let y:=run T rawSeed paid
  have h : TexEpochMeasuredBankCut T rawSeed paid 37 ownsA ownsB ∧
      y.headA=(-3:Int)*Int.ofNat N ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
      (∀ z,stationarySlotOld two (y.tapeA z)=stationarySlotOld two (c.tapeA z)) ∧
      (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
        stationarySlotPayload two (y.tapeA z)=(if z=0 then (1:Fin 2) else 0)) ∧ paid=14*N+2 :=
    texActualRootOriginScratchPrepareMaterial low high c N positive entry leftPose chart ownsA ownsB writesA grantA grantB
  unfold y at h
  rw [eq] at h
  exact h

end TwoTapes.Physical.Preparation
