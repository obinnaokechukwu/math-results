module
public import WindowTexActualDetectorParkedReverse
public import WindowTexActualEpochLaneGuideLens
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Return actual staged record to W-left from the true saved-band
pose. The first scan uses nonlogical W-high on its bounded
[W+6m,W+8m] corridor, never a sign cell. The second uses recordLeft
only *within W*. Thus the shared saved-left marker at W+7m+1
can safely remain for every remaining logical lane. -/
theorem texOriginalActualShiftReturnsFromSavedToW {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m : Nat) (range : W+Int.ofNat (6*m)≤c.headB ∧ c.headB≤W+Int.ofNat (8*m))
    (wallChart : ∀ z,W+Int.ofNat (6*m)≤z→z≤c.headB→
      texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (leftChart : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ z,W≤z→z≤c.headB → ownsB z) :
    let wall := fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let first := taggedSeekTable .b .reverse (fun _ : Fin a=>false) wall
    let second := taggedSeekTable .b .reverse (fun _ : Fin a=>false) (texEpochRecordLeftRead hg)
    let T := phaseSpliceTable first second (1:Fin 2) (0:Fin 2)
    let d := (c.headB-(W+Int.ofNat (6*m))).toNat+1
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) (d+(6*m+1)) (phaseSpliceNewMode 2 (1:Fin 2))
      c.headA W ownsA ownsB ∧ d+(6*m+1)≤8*m+2 := by
  intro wall first second T d
  have nn : 0≤Int.ofNat (6*m) := Int.natCast_nonneg _
  have firstRun := texActualDetectorParkedBReverse wall c entry (W+Int.ofNat (6*m)) range.1 wallChart ownsA ownsB park
    (fun z lo hi=>lease z (by omega) hi)
  let x : Configuration 2 a (TexEpochRecordGuideSize r*b) := ⟨0,c.tapeA,c.tapeB,c.headA,W+Int.ofNat (6*m)⟩
  have secondRun := texActualDetectorParkedBReverse (texEpochRecordLeftRead hg) x rfl W
    (by dsimp [x]; omega) leftChart ownsA ownsB park
    (fun z lo hi=>lease z lo (hi.trans range.1))
  have clock : (x.headB-W).toNat+1=6*m+1 := by dsimp [x]; omega
  rw [clock] at secondRun
  refine ⟨readOnlyBankAppend first second c d (6*m+1) (1:Fin 2) (0:Fin 2) (1:Fin 2)
    c.headA (W+Int.ofNat (6*m)) c.headA W ownsA ownsB firstRun secondRun (Nat.succ_pos _),?_⟩
  have bound : (c.headB-(W+Int.ofNat (6*m))).toNat≤2*m := by
    apply Int.toNat_le.mpr
    have upper:=range.2
    change c.headB≤W+((8*m:Nat):Int) at upper
    change c.headB-(W+((6*m:Nat):Int))≤((2*m:Nat):Int)
    omega
  change (c.headB-(W+Int.ofNat (6*m))).toNat+1+(6*m+1)≤8*m+2
  calc
    _≤2*m+1+(6*m+1) := Nat.add_le_add_right (Nat.add_le_add_right bound 1) _
    _=8*m+2 := by omega

end TwoTapes.Physical.Preparation
