module
public import WindowTexOriginalActualRetainedParkedBReverse
public import WindowTexActualMovingLaneReanchorsMaterial
public import WindowTexOriginalActualRetainedEdgeConsumes
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- After the actual increasing child record has been read back
into the active A slot, the B head is at the physical child record
end. Seek one still-live logical lane column cue (not the nonlogical
W-high, whose bit also stores signs beyond W), then use the real
slot-low and the bounded W-high return. No cue is retired here;
the subsequent selected signed writer owns that operation. -/
theorem texOriginalActualMovingReturnInitialReanchor {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (slotLow : Fin a → Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (Aj W Bc : Int) (m e n h : Nat) (mp : 0<m) (ep : e≤m)
    (reverse : Bool) (within : 2*m≤h ∧ h≤4*m)
    (atA : c.headA=Aj+Int.ofNat (4*m))
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (atB : c.headB=Bc+Int.ofNat (e+4*m))
    (large : 4≤n)
    (cueChart : ∀ z,W+Int.ofNat (if reverse then h+2*m else h-2*m)≤z → z≤c.headB →
      texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=
          decide (z=W+Int.ofNat (if reverse then h+2*m else h-2*m)))
    (wall : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (aChart : ∀ i≤4*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int → Prop)
    (aLease : ∀ i≤4*m,ownsA (Aj+Int.ofNat i))
    (bLease : ∀ z,W≤z → z≤c.headB → ownsB z) :
    let mark := fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let wHigh := fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let seek := taggedSeekTable .b .reverse (fun _ : Fin a=>false) mark
    let home := phaseSpliceTable (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) slotLow .left .stay false)
      (texOriginalActualRetainedEdgeRewindTable (a:=a) wHigh true) (1:Fin 2) (0:Fin 2)
    let T := phaseSpliceTable seek home (1:Fin 2) (0:Fin 4)
    let cue := W+Int.ofNat (if reverse then h+2*m else h-2*m)
    let d := (c.headB-cue).toNat+1
    let q := 4*m+1+((W+Int.ofNat (6*m)-cue).toNat+1)
    ReadOnlyBankRun T (phaseSpliceOldCfg 4 c) (d+q)
      (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))) Aj (W+Int.ofNat (6*m)) ownsA ownsB ∧
      d+q≤(n+17)*m+3 := by
  intro mark wHigh seek home T cue d q
  have idx : (if reverse then h+2*m else h-2*m)≤6*m := by cases reverse <;> simp <;> omega
  have cueRange : W≤cue ∧ cue≤W+Int.ofNat (6*m) := by
    dsimp [cue]
    have nonneg := Int.natCast_nonneg (if reverse then h+2*m else h-2*m)
    have upper := Int.ofNat_le.mpr idx
    omega
  have wallHigh : W+Int.ofNat (6*m)≤c.headB := by
    rw [atB,layout]
    have ncap : 6*m≤(n+2)*m := Nat.mul_le_mul_right m (by omega)
    have cap : Int.ofNat (6*m)≤Int.ofNat ((n+2)*m) := Int.ofNat_le.mpr ncap
    have nn : 0≤Int.ofNat (e+4*m) := Int.natCast_nonneg _
    omega
  have cueReach : cue≤c.headB := le_trans cueRange.2 wallHigh
  have park : ownsA c.headA := by rw [atA]; exact aLease _ le_rfl
  have first := texOriginalActualRetainedParkedBReverse mark c entry cue cueReach cueChart ownsA ownsB park
    (fun z lo hi=>bLease z (le_trans cueRange.1 lo) hi)
  let x : Configuration 2 a (TexEpochRecordGuideSize r*b) := ⟨0,c.tapeA,c.tapeB,c.headA,cue⟩
  have wChart (z : Int) (lo : x.headB≤z) (hi : z≤W+Int.ofNat (6*m)) :
      wHigh (x.tapeB z)=decide (z=W+Int.ofNat (6*m)) := by
    change cue≤z at lo
    let i := (z-W).toNat
    have cast : Int.ofNat i=z-W := Int.toNat_of_nonneg (by omega)
    have pose : z=W+Int.ofNat i := by omega
    have ib : i≤6*m := Int.ofNat_le.mp (show Int.ofNat i≤Int.ofNat (6*m) by rw [cast]; omega)
    change texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=_
    rw [pose,wall i ib]
    apply decide_eq_decide.mpr
    constructor
    · intro eq; rw [eq]
    · intro eq; exact Int.ofNat_inj.mp (Int.add_left_cancel eq)
  obtain ⟨second,cap⟩ := texActualMovingLaneReanchorsMaterial slotLow wHigh x rfl Aj W m mp atA
    cueRange aChart wChart ownsA ownsB aLease (fun z lo hi=>bLease z lo (le_trans hi wallHigh))
  have homeEq : home=phaseSpliceTable
      (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) slotLow .left .stay false)
      (texActualMovingWHighRightRows (a:=a) wHigh) (1:Fin 2) (0:Fin 2) := by
    have rowEq : texOriginalActualRetainedEdgeRewindTable (a:=a) wHigh true=texActualMovingWHighRightRows (a:=a) wHigh := by
      funext mode aa bb
      rfl
    unfold home
    rw [rowEq]
  rw [←homeEq] at second
  refine ⟨readOnlyBankAppend seek home c d q (1:Fin 2) (0:Fin 4)
    (phaseSpliceNewMode 2 (1:Fin 2)) c.headA cue Aj (W+Int.ofNat (6*m))
    ownsA ownsB first second (by dsimp [q]; omega),?_⟩
  have sb : c.headB-W≤Int.ofNat ((n+7)*m) := by
    rw [atB,layout]
    have sum : (n+7)*m=(n+2)*m+5*m := by rw [show n+7=n+2+5 by omega,Nat.add_mul]
    have limit : e+4*m≤5*m := by omega
    have bound : Int.ofNat (e+4*m)≤Int.ofNat (5*m) := Int.ofNat_le.mpr limit
    have sumcast : Int.ofNat ((n+7)*m)=Int.ofNat ((n+2)*m)+Int.ofNat (5*m) :=
      (congrArg Int.ofNat sum).trans (Int.ofNat_add_ofNat _ _)
    rw [sumcast]
    omega
  have lenCast : Int.ofNat (c.headB-cue).toNat=c.headB-cue := Int.toNat_of_nonneg (by omega)
  have dl : (c.headB-cue).toNat≤(n+7)*m := Int.ofNat_le.mp
    (show Int.ofNat (c.headB-cue).toNat≤Int.ofNat ((n+7)*m) by rw [lenCast]; omega)
  have qcap : q≤10*m+2 := cap
  dsimp [d]
  calc
    (c.headB-cue).toNat+1+q ≤ (n+7)*m+1+(10*m+2) := by omega
    _ = (n+17)*m+3 := by rw [Nat.add_mul,Nat.add_mul]; omega

end TwoTapes.Physical.Preparation
