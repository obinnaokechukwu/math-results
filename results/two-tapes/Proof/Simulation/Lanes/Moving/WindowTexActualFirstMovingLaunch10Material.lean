module
public import WindowTexActualFirstMovingStationaryHighToWMaterial
public import WindowUnarySignedRulerSweepPair
public import WindowTexActualSelectedSlotOneRepositionMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fresh faithful literal final10. The actual D-high scan reaches
W-left; the retained first short ruler advances B exactly m, resets A
to A1, then the true whole-slot scan advances A to A2. All three
blocks are read only and use the prescribed finite state count. -/
def texActualFirstMovingLaunch10TableMaterial {a b : Nat}
    (dHigh : Fin b→Bool) (lo hi wholeHigh : Fin a→Bool) : Table 10 a b :=
  let seek:=texActualFirstMovingStationaryHighToWTableMaterial (a:=a) dHigh
  let pair:=signedRulerSweepPair (b:=b) lo hi .right .stay true false
  let front:=phaseSpliceTable seek pair (1:Fin 2) (0:Fin 4)
  phaseSpliceTable front (texActualAdvanceFirstSlotTableMaterial (b:=b) wholeHigh) (5:Fin 6) (0:Fin 4)

theorem texActualFirstMovingLaunch10MeasuredMaterial {a b : Nat}
    (dHigh : Fin b→Bool) (lo hi wholeHigh : Fin a→Bool)
    (c : Configuration 2 a b) (entry : c.state=0)
    (L m width : Nat) (mp : 0<m) (wp : 0<width)
    (dChart : ∀ i≤4*L,dHigh (c.tapeB (c.headB+Int.ofNat i))=decide (i=4*L))
    (short : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (whole : ∀ i<width,wholeHigh (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=width))
    (ownsA ownsB : Int→Prop)
    (shortLease : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (wholeLease : ∀ i≤width,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤4*L+1+m,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualFirstMovingLaunch10TableMaterial dHigh lo hi wholeHigh
    let seed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 4 c)
    let paid:=(4*L+1)+(m+m)+(width+1)
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 9 ownsA ownsB ∧
    out=⟨9,c.tapeA,c.tapeB,c.headA+Int.ofNat width,c.headB+Int.ofNat (4*L+1+m)⟩ := by
  intro T seed paid out
  let seek:=texActualFirstMovingStationaryHighToWTableMaterial (a:=a) dHigh
  let pair:=signedRulerSweepPair (b:=b) lo hi .right .stay true false
  let front:=phaseSpliceTable seek pair (1:Fin 2) (0:Fin 4)
  let advance:=texActualAdvanceFirstSlotTableMaterial (b:=b) wholeHigh
  let firstPaid:=4*L+1
  let firstOut:=run seek c firstPaid
  let x:=phaseSpliceView (0:Fin 2) firstOut
  have park : ownsA c.headA := by simpa using wholeLease 0 (Nat.zero_le _)
  obtain ⟨first,firstPose⟩:=texActualFirstMovingStationaryHighToWMeasuredMaterial dHigh c entry firstPaid
    (by dsimp [firstPaid]; omega)
    (fun i h=> (dChart i (by dsimp [firstPaid] at h; omega)).trans (decide_eq_decide.mpr (by dsimp [firstPaid]; omega)))
    ownsA ownsB park (fun i h=>bLease i (by dsimp [firstPaid] at h; omega))
  have xPose : x=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat firstPaid⟩ := by
    unfold x firstOut
    rw [firstPose]
    rfl
  have pairLease₁ (i : Nat) (h : i≤m) : ownsB (signedRulerAddress x.headB .right i) := by
    rw [xPose]
    change ownsB (signedRulerAddress (c.headB+Int.ofNat firstPaid) .right i)
    have address : signedRulerAddress (c.headB+Int.ofNat firstPaid) .right i=c.headB+Int.ofNat (firstPaid+i) := by
      simp [signedRulerAddress,Motion.delta,Int.ofNat_eq_natCast,Int.add_assoc]
    rw [address]
    exact bLease _ (by dsimp [firstPaid]; omega)
  have pairLease₂ (i : Nat) (_h : i≤m-1) :
      ownsB (signedRulerAddress (signedRulerAddress x.headB .right m) .stay i) := by
    simpa only [signedRulerAddress,Motion.delta,Int.zero_mul,Int.add_zero] using pairLease₁ m le_rfl
  obtain ⟨pairEarly,pairEnd,pairVisits⟩:=signedRulerSweepPairRun lo hi .right .stay true false x m mp rfl
    (fun i h=>by rw [xPose]; exact short i h) ownsA ownsB
    (fun i h=>by rw [xPose]; exact shortLease i h) pairLease₁ pairLease₂
  let pairOut:=run pair (phaseSpliceView (0:Fin 4) firstOut) (m+m)
  have xSeed : phaseSpliceOldCfg 2 x=phaseSpliceView (0:Fin 4) firstOut := rfl
  have pairPose : pairOut=⟨3,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (firstPaid+m)⟩ := by
    unfold pairOut
    rw [←xSeed,pairEnd,xPose]
    simp [signedRulerAddress,Motion.delta,Int.ofNat_eq_natCast,Int.add_assoc]
  have second : TexEpochMeasuredBankCut pair (phaseSpliceView (0:Fin 4) firstOut) (m+m) 3 ownsA ownsB := by
    rw [←xSeed]
    exact ⟨pairEarly,congrArg Configuration.state pairEnd,pairVisits⟩
  obtain ⟨frontCut,frontEnd⟩:=texEpochMeasuredBankAppend seek pair c firstPaid (m+m) 1 0 3
    ownsA ownsB first second (by omega)
  let frontOut:=run front (phaseSpliceOldCfg 4 c) (firstPaid+(m+m))
  let y:=phaseSpliceView (0:Fin 2) frontOut
  have frontPose : frontOut=phaseSpliceNewCfg 2 pairOut := frontEnd
  have yPose : y=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (firstPaid+m)⟩ := by
    unfold y
    rw [frontPose,pairPose]
    rfl
  have parkB : ownsB y.headB := by
    rw [yPose]
    exact bLease (firstPaid+m) (by dsimp [firstPaid]; omega)
  have finalRun:=texActualAdvanceFirstSlotMeasuredMaterial wholeHigh y width wp rfl
    (fun i h=>by rw [yPose]; exact whole i h)
    ownsA ownsB (fun i h=>by rw [yPose]; exact wholeLease i h) parkB
  have ySeed : phaseSpliceOldCfg 2 y=phaseSpliceView (0:Fin 4) frontOut := rfl
  have third : TexEpochMeasuredBankCut advance (phaseSpliceView (0:Fin 4) frontOut) (width+1) 3 ownsA ownsB := by
    rw [←ySeed]
    exact ⟨finalRun.1,congrArg Configuration.state finalRun.2.1,finalRun.2.2⟩
  obtain ⟨wholeCut,wholeEnd⟩:=texEpochMeasuredBankAppend front advance (phaseSpliceOldCfg 4 c)
     (firstPaid+(m+m)) (width+1) 5 0 3 ownsA ownsB frontCut third (by omega)
  refine ⟨wholeCut,?_⟩
  have exactEnd : out=phaseSpliceNewCfg 6 (run advance (phaseSpliceView (0:Fin 4) frontOut) (width+1)) := wholeEnd
  rw [exactEnd,←ySeed,finalRun.2.1,yPose]
  rfl

end TwoTapes.Physical.Preparation
