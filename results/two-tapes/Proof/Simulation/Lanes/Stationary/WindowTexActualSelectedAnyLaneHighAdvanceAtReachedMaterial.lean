module
public import WindowTexActualEnlargedStationaryHighAtReachedMaterial
public import WindowTexActualSelectedEnlargedAdvanceA2Material
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual chosen distinct high-author8 then genuine A1→A2 advance4,
following the actual selected sign endpoint. Both physical charts
are independent: real parent D-left/end and W-left, actual whole
slot A high. The high authors the actual stationary extra field and
the next read-only bank sees that exact reached physical output. -/
theorem texActualSelectedAnyLaneHighAdvanceAtReachedMaterial {q p a b k r : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (recordEnd : Fin b→Bool) (lane : Fin k)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (A1 Bp : Int) (K s u m L : Nat) (kp : 0<k) (mp : 0<m) (up : 0<u)
    (uScale : u≤2*m) (two : 2*m≤L) (header : s+1≤L) (Kp : 0<K)
    (atA : x.headA=A1)
    (whole : ∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m))
    (ownsA ownsB writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i)) :
    let n:=k+10
    let S:=n+15
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((n+2)*m)
    let span:=8*m+1+lane.val
    let sign:=W+Int.ofNat span
    x.headB=sign →
    (∀ z,W≤z→z<Bc-2→texEpochRecordLeftRead hg (x.tapeB z)=decide (z=W)) →
    (∀ i≤4*L,texEpochRecordLeftRead hg (x.tapeB (Dp+Int.ofNat i))=decide (i=0)) →
    (∀ i≤4*L,recordEnd (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (Dp+Int.ofNat i)))=decide (i=4*L)) →
    (∀ z,Bp≤z→z<Bp+Int.ofNat (S*L) → ownsB z∧writesB z) →
    let high:=texActualMirrorToStationaryHighAuthorTableMaterial (a:=TexActualSuccessShiftA p a) G hg recordEnd
    let highSeed:=phaseSpliceView (0:Fin 8) x
    let highPaid:=span+4*L+3
    let mid:=run high highSeed highPaid
    let navHigh:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let advance:=texActualAdvanceFirstSlotTableMaterial (b:=TexEpochRecordGuideSize r*b) navHigh
    let advanceSeed:=phaseSpliceView (0:Fin 4) mid
    let advancePaid:=K*m+1
    let out:=run advance advanceSeed advancePaid
    TexEpochMeasuredBankCut high highSeed highPaid 7 ownsA ownsB ∧ highPaid≤(k+11)*L ∧
    TexEpochMeasuredBankCut advance advanceSeed advancePaid 3 ownsA ownsB ∧ advancePaid≤(K+1)*L ∧
    out.headA=A1+Int.ofNat (K*m) ∧ out.headB=Dp ∧ out.tapeA=x.tapeA ∧ out.tapeB=mid.tapeB ∧
    (∀ i≤4*L,texEpochLaneGuideRead G hg (out.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (x.tapeB z) ∧
      ∀ l : Fin (k+1),l≠Fin.last k→texEpochLaneGuideRead G hg (out.tapeB z) l=texEpochLaneGuideRead G hg (x.tapeB z) l) ∧
    (∀ z,(∀ i≤4*L,z≠Dp+Int.ofNat i) → out.tapeB z=x.tapeB z) := by
  intro n S Dp W Bc span sign atSign wLeft dLeft dEnd rect high highSeed highPaid mid navHigh advance advanceSeed advancePaid out
  let c:=phaseSpliceView (0:Fin 2) x
  have p : 0<K*L := Nat.mul_pos Kp (by omega)
  have parkA : ownsA c.headA := by change ownsA x.headA; rw [atA]; simpa using parentA 0 p
  obtain ⟨highCut,highClock,aPose,bPose,sameA,dHigh,held,outside⟩:=
    texActualEnlargedStationaryHighAtReachedMaterial G hg recordEnd c rfl Bp K s u m L lane
      kp mp up uScale two header ownsA ownsB writesB parkA atSign wLeft dLeft dEnd rect
  have seedEq : highSeed=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) := rfl
  let z:=phaseSpliceView (0:Fin 2) mid
  have zA : z.headA=A1 := aPose.trans atA
  have zB : z.headB=Dp := bPose
  have zTape : z.tapeA=x.tapeA := sameA
  have zChart (i : Nat) (h : i<K*m) : rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (z.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m) := by
    rw [zTape]
    exact whole i h
  have parkB : ownsB z.headB := by
    rw [zB]
    have lo : Bp≤Dp := by dsimp [Dp]; omega
    have hi : Dp<Bp+Int.ofNat (S*L) := by
      have r : L≤S*L := by
        have v : 1*L≤S*L := Nat.mul_le_mul_right _ (by dsimp [S,n]; omega)
        simpa only [Nat.one_mul] using v
      exact Int.add_lt_add_left (Int.ofNat_lt.mpr (show s<S*L by omega)) Bp
    exact (rect Dp lo hi).1
  obtain ⟨advRun,advClock⟩:=texActualSelectedEnlargedAdvanceA2FromA1Material hN hw ha hA hp
    z rfl A1 K m L Kp mp two zA zChart ownsA ownsB parkB parentA
  have advSeedEq : advanceSeed=phaseSpliceOldCfg 2 z := rfl
  have outPose : out=⟨3,z.tapeA,z.tapeB,A1+Int.ofNat (K*m),z.headB⟩ := advRun.2.1
  refine ⟨?_,highClock,?_,advClock,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [seedEq]; exact highCut
  · rw [advSeedEq]
    exact ⟨advRun.1,congrArg Configuration.state advRun.2.1,advRun.2.2⟩
  · rw [outPose]
  · rw [outPose,zB]
  · rw [outPose,zTape]
  · rw [outPose]; rfl
  · intro i h
    rw [outPose]
    exact dHigh i h
  · intro t
    rw [outPose]
    exact held t
  · intro t no
    rw [outPose]
    exact outside t no

end TwoTapes.Physical.Preparation
