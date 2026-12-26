module
public import WindowTexOriginalActualShiftRetainedCuePaid
public import WindowTexActualDetectorParkedReverse
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- After genuine active-stage cap authoring A is at interior
stage near and B is at original short high. Seek the *selected*
temporary retained-start guide through the local corridor, not
recordLeft (the saved marker may be true) and not the nonlogical
sign field. Then pay one actual erase at the recovered retained
column. All actual stage caps/tuples and original B records hold. -/
theorem texOriginalActualShiftReturnsToRetainedCue {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W Bc : Int) (n m used : Nat) (mp : 0<m) (fits : used≤m) (np : 0<n)
    (layout : Bc=W+Int.ofNat ((n+2)*m)) (atHigh : c.headB=Bc-2)
    (chart : ∀ z,W+Int.ofNat used≤z→z≤c.headB→
      texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=W+Int.ofNat used))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ z,W+Int.ofNat used≤z→z≤c.headB→ ownsB z)
    (grant : writesB (W+Int.ofNat used)) :
    let target := W+Int.ofNat used
    let mark := fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let seek := taggedSeekTable .b .reverse (fun _ : Fin a=>false) mark
    let erase := texOriginalActualShiftRetainedCueRows (a:=a) D hg lane false
    let T := phaseSpliceTable seek erase (1:Fin 2) (0:Fin 2)
    let d := (c.headB-target).toNat+1
    let R := run T (phaseSpliceOldCfg 2 c)
    let y := R (d+1)
    (∀ t<d+1,(R t).state≠phaseSpliceNewMode 2 (1:Fin 2)) ∧ y.state=phaseSpliceNewMode 2 (1:Fin 2) ∧
    y.headA=c.headA ∧ y.headB=target ∧ y.tapeA=c.tapeA ∧
    (∀ z,target≤z→z≤c.headB→mark (y.tapeB z)=false) ∧
    (∀ z,z≠target→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t≤d+1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ d+1≤(n+2)*m := by
  intro target mark seek erase T d R y
  have cap : 3*m≤(n+2)*m := Nat.mul_le_mul_right m (by omega)
  have targetLe : target≤c.headB := by
    rw [atHigh,layout]
    dsimp [target]
    have h : Int.ofNat (3*m)≤Int.ofNat ((n+2)*m) := Int.ofNat_le.mpr cap
    have e : Int.ofNat used≤Int.ofNat m := Int.ofNat_le.mpr fits
    have mInt : 0<Int.ofNat m := Int.ofNat_lt.mpr mp
    change ((3*m:Nat):Int)≤(((n+2)*m:Nat):Int) at h
    change (used:Int)≤(m:Int) at e
    change 0<(m:Int) at mInt
    change W+(used:Int)≤W+(((n+2)*m:Nat):Int)-2
    omega
  have first := texActualDetectorParkedBReverse mark c entry target targetLe chart ownsA ownsB park lease
  let x : Configuration 2 a (TexEpochRecordGuideSize r*b) := ⟨0,c.tapeA,c.tapeB,c.headA,target⟩
  obtain ⟨mode,aa,bb,held,cleared,outside,other,leftHeld,rawHeld,visits,_⟩ :=
    texOriginalActualShiftRetainedCuePaid D hg lane false x rfl ownsA ownsB writesB park (lease target le_rfl targetLe) grant
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst seek erase (1:Fin 2) (0:Fin 2) c d
    (congrArg Configuration.state first.2.1) first.1
  have inlet : phaseSpliceView (0:Fin 2) (run seek c d)=x := by rw [first.2.1]; rfl
  have endExact : y=phaseSpliceNewCfg 2 (run erase x 1) := by
    have h := post 0
    rw [inlet] at h
    exact h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    change (run T (phaseSpliceOldCfg 2 c) t).state=_ at eq
    rw [pre t (by omega)] at eq
    have v := congrArg Fin.val eq
    change (run seek c t).state.val=3 at v
    have bound := (run seek c t).state.isLt
    omega
  · rw [endExact]; exact congrArg (phaseSpliceNewMode 2) mode
  · rw [endExact]; exact aa
  · rw [endExact]; exact bb
  · rw [endExact]; exact held
  · intro z lo hi
    rw [endExact]
    by_cases eq : z=target
    · rw [eq]; exact cleared
    · have u := outside z eq
      change (run erase x 1).tapeB z=c.tapeB z at u
      change mark ((run erase x 1).tapeB z)=false
      rw [u]
      change texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false
      rw [chart z lo hi,decide_eq_false eq]
  · intro z hz
    rw [endExact]; exact outside z hz
  · intro z j hj
    rw [endExact]; exact other z j hj
  · intro z
    rw [endExact]; exact leftHeld z
  · intro z
    rw [endExact]; exact rawHeld z
  · intro t ht
    by_cases before : t≤d
    · change ownsA (run T (phaseSpliceOldCfg 2 c) t).headA ∧ ownsB (run T (phaseSpliceOldCfg 2 c) t).headB
      rw [pre t before]
      exact first.2.2 t before
    · have eq : t=d+1 := by omega
      rw [eq,show R (d+1)=y from rfl,endExact]
      exact visits 1 le_rfl
  · change (c.headB-(W+Int.ofNat used)).toNat+1+1≤(n+2)*m
    have lower : 2≤(n+2)*m := by omega
    have bound : (c.headB-(W+Int.ofNat used)).toNat≤(n+2)*m-2 := by
      apply Int.toNat_le.mpr
      rw [atHigh,layout]
      change W+(((n+2)*m:Nat):Int)-2-(W+(used:Int))≤((((n+2)*m-2):Nat):Int)
      omega
    omega

end TwoTapes.Physical.Preparation
