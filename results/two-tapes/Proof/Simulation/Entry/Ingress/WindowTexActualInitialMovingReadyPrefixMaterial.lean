module
public import WindowTexOriginalRetainedRightGuideMaterial
public import WindowTexOriginalActualShiftFindsActiveStageInlet
public import WindowTexOriginalRetainedActuallyFindsSignedWStart
import Lean.Elab.Tactic.Omega
public import WindowTexActualInitialMovingReadyTableMaterial
public import WindowTexActualInitialMovingReadyWallCueMaterial
public import WindowTexOriginalMeasuredWriteBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original four-state right-guide seek and one paid left
stroke. Uses the real short-high pose and physically echoes every
A and B word throughout. -/
theorem texActualInitialMovingReadyRightHighMaterial {a b:Nat}
    (guide:Fin b→Bool) (c:Configuration 2 a b) (entry:c.state=0)
    (Bc:Int) (order:c.headB≤Bc-2)
    (chart:∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ownsA ownsB:Int→Prop) (park:ownsA c.headA)
    (lease:∀ z,c.headB≤z → z≤Bc-1 → ownsB z) :
    let near:=texOriginalRetainedSeekParentRight (a:=a) guide
    let back:=texOriginalRetainedLeaveRightGuide (a:=a) (b:=b)
    let T:=phaseSpliceTable near back (1:Fin 2) (0:Fin 2)
    let paid:=((Bc-1)-c.headB).toNat+1+1
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) paid (3:Fin 4) c.headA (Bc-2) ownsA ownsB := by
  intro near back T paid
  have first:=texOriginalRetainedActualParentRight guide c entry (Bc-1) (by omega) chart ownsA ownsB park lease
  let x:Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,Bc-1⟩
  have echo {n:Nat}(tape:Int→Fin n)(z:Int):overwrite tape z (tape z)=tape:=by
    funext i
    by_cases eq:i=z <;> simp [overwrite,eq]
  have backEnd:run back x 1=⟨1,c.tapeA,c.tapeB,c.headA,Bc-2⟩:=by
    change step back x=_
    unfold step
    dsimp only [back,x,texOriginalRetainedLeaveRightGuide]
    rw [ite_eq_left rfl,echo,echo]
    simp only [Motion.delta,Int.add_zero]
    have backShift:Bc-1+(-1)=Bc-2:=by omega
    rw [backShift]
  have backRun:ReadOnlyBankRun back x 1 1 c.headA (Bc-2) ownsA ownsB:=by
    refine ⟨?_,backEnd,?_⟩
    · intro t ht
      have eq:t=0:=by omega
      subst t
      change (0:Fin 2)≠1
      decide
    · intro t ht
      rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨park,lease (Bc-1) (by omega) le_rfl⟩
      · rw [backEnd]
        exact ⟨park,lease (Bc-2) order (by omega)⟩
  exact readOnlyBankAppend near back c (((Bc-1)-c.headB).toNat+1) 1 (1:Fin 2) (0:Fin 2) (1:Fin 2)
    c.headA (Bc-1) c.headA (Bc-2) ownsA ownsB first backRun (by decide)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The first moving slot arrives at W+m. The real bounded wall
seek, selected cue author, caller-right seek and one left reach
the original B short high. No A short ruler is required yet. -/
theorem texActualInitialMovingReadyPrefixMaterial {a b r k : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (guide : Fin (TexEpochRecordGuideSize r*b) → Bool)
    (guideFactor : ∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y → guide x=guide y)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W Bc : Int) (m n : Nat) (mp : 0<m) (np : 10≤n)
    (atB : c.headB=W+Int.ofNat m) (layout : Bc=W+Int.ofNat ((n+2)*m))
    (wallChart : ∀ z,c.headB≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (rightChart : ∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (zero : ∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false)
    (ownsA ownsB writesB : Int → Prop) (park : ownsA c.headA)
    (lease : ∀ z,c.headB≤z → z≤Bc-1 → ownsB z) (grant : writesB (W+Int.ofNat (6*m))) :
    let wall:=texOriginalActualShiftChildRightSeek (a:=a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    let cue:=texOriginalActualShiftRetainedCueRows (a:=a) D hg lane true
    let near:=texOriginalRetainedSeekParentRight (a:=a) guide
    let high:=phaseSpliceTable near (texOriginalRetainedLeaveRightGuide (a:=a) (b:=TexEpochRecordGuideSize r*b)) (1:Fin 2) (0:Fin 2)
    let p4:=phaseSpliceTable wall cue (1:Fin 2) (0:Fin 2)
    let T:=phaseSpliceTable p4 high (3:Fin 4) 0
    let seed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)
    let H:=W+Int.ofNat (6*m)
    let paid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=7 ∧
    y.headA=c.headA ∧ y.headB=Bc-2 ∧ y.tapeA=c.tapeA ∧
    (∀ z,H≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (y.tapeB z) lane.castSucc=decide (z=H)) ∧
    (∀ z,z≠H → y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc → texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧ paid≤(n+6)*m := by
  intro wall cue near high p4 T seed H paid R y
  have mulCast : Int.ofNat ((n+2)*m) =
      Int.ofNat (6*m) + Int.ofNat ((n-4)*m) := by
    exact (congrArg Int.ofNat (show (n+2)*m=6*m+(n-4)*m by rw [←Nat.add_mul,show 6+(n-4)=n+2 by omega])).trans (Int.ofNat_add_ofNat (6*m) ((n-4)*m)).symm
  have hLe:H≤Bc-2:=by
    dsimp only [H]
    rw [layout,mulCast]
    have big : n-4≤(n-4)*m := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n-4) mp
    have bound:4≤(n-4)*m:=Nat.le_trans (by omega) big
    have signedBound: (4:Int)≤Int.ofNat ((n-4)*m):=Int.ofNat_le.mpr bound
    omega
  obtain ⟨first,mode,aPose,bPose,tapeA,mark,off,other,left,raw⟩:=
    texActualInitialMovingReadyWallCueMaterial D hg lane c entry W m atB wallChart
      ownsA ownsB writesB park
      (fun v lo hi=>lease v lo (by omega)) grant
  let mid:=run p4 (phaseSpliceOldCfg 2 c) (5*m+1+1)
  let z:=phaseSpliceView (0:Fin 2) mid
  have zB:z.headB=H:=bPose
  have zA:z.headA=c.headA:=aPose
  have zChart (v:Int)(lo:z.headB≤v)(hi:v≤Bc-1):guide (z.tapeB v)=decide (v=Bc-1):=
    (guideFactor _ _ (raw v)).trans (rightChart v (by change H≤v; rw [←zB]; exact lo) hi)
  have highRun:=texActualInitialMovingReadyRightHighMaterial guide z rfl Bc
    (by rw [zB]; exact hLe) zChart ownsA ownsB (zA.symm ▸ park)
    (fun v lo hi=>lease v (by
      have cLe:c.headB≤H:=by
        rw [atB]
        exact Int.add_le_add_left (Int.ofNat_le.mpr (by omega : m≤6*m)) W
      exact cLe.trans (zB ▸ lo)) hi)
  let q:=((Bc-1)-H).toNat+1+1
  have typed:ReadOnlyBankRun high (phaseSpliceView (0:Fin 4) mid) q (3:Fin 4) mid.headA (Bc-2) ownsA ownsB:=by
    have shift:((Bc-1)-z.headB).toNat+1+1=q:=by rw [zB]
    change ReadOnlyBankRun high (phaseSpliceOldCfg 2 z) (((Bc-1)-z.headB).toNat+1+1) (3:Fin 4) z.headA (Bc-2) ownsA ownsB at highRun
    rw [shift] at highRun
    exact highRun
  let out:Configuration 4 a _:=⟨3,mid.tapeA,mid.tapeB,mid.headA,Bc-2⟩
  have meas:TexOriginalMeasuredWriteBank high (phaseSpliceView (0:Fin 4) mid) q out ownsA ownsB:=
    ⟨typed.1,typed.2.1,typed.2.2⟩
  have full:=texOriginalMeasuredWriteBankAppend p4 high (phaseSpliceOldCfg 2 c) mid (0:Fin 4) out
    (5*m+1+1) q (by dsimp [q]; omega) ownsA ownsB first meas
  rw [show mid.state=3 from mode] at full
  have clock:paid=(5*m+1+1)+q:=by dsimp only [paid,q]; omega
  have pose:y=phaseSpliceNewCfg 4 out:=by
    change run T seed paid=_
    rw [clock]
    exact full.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose,clock]; exact full
  · rw [pose]; rfl
  · rw [pose]; exact aPose
  · rw [pose]; rfl
  · rw [pose]; exact tapeA
  · intro v lo hi
    rw [pose]
    change texEpochLaneGuideRead D hg (mid.tapeB v) lane.castSucc=decide (v=H)
    by_cases eq:v=H
    · rw [eq]
      exact mark.trans (decide_eq_true_eq.mpr rfl).symm
    · rw [off v eq,zero v lo hi,decide_eq_false eq]
  · intro v ne; rw [pose]; exact off v ne
  · intro v j hj; rw [pose]; exact other v j hj
  · intro v; rw [pose]; exact left v
  · intro v; rw [pose]; exact raw v
  · have cast:Int.ofNat ((Bc-1)-H).toNat=(Bc-1)-H:=Int.toNat_of_nonneg (by omega)
    have paidCast:Int.ofNat paid=Int.ofNat (5*m)+2+((Bc-1)-H)+2:=by
      dsimp only [paid]
      let v:=((Bc-1)-H).toNat
      have split1:= (Int.ofNat_add_ofNat (5*m+1+1+v+1) 1).symm
      have split2:= (Int.ofNat_add_ofNat (5*m+1+1+v) 1).symm
      have split3:= (Int.ofNat_add_ofNat (5*m+1+1) v).symm
      have split4:= (Int.ofNat_add_ofNat (5*m+1) 1).symm
      have split5:= (Int.ofNat_add_ofNat (5*m) 1).symm
      change Int.ofNat (5*m+1+1+v+1+1)=_
      calc
        Int.ofNat (5*m+1+1+v+1+1) = Int.ofNat (5*m+1+1+v+1)+1 := split1
        _ = Int.ofNat (5*m+1+1+v)+1+1 := congrArg (fun x:Int=>x+1) split2
        _ = Int.ofNat (5*m+1+1)+Int.ofNat v+1+1 := congrArg (fun x:Int=>x+1+1) split3
        _ = Int.ofNat (5*m+1)+1+Int.ofNat v+1+1 := congrArg (fun x:Int=>x+Int.ofNat v+1+1) split4
        _ = Int.ofNat (5*m)+1+1+Int.ofNat v+1+1 := congrArg (fun x:Int=>x+1+Int.ofNat v+1+1) split5
        _ = Int.ofNat (5*m)+2+((Bc-1)-H)+2 := by
          have vCast:Int.ofNat v=(Bc-1)-H:=cast
          rw [vCast]
          omega
    have limCast:Int.ofNat ((n+6)*m)=Int.ofNat ((n+2)*m)+Int.ofNat (4*m):=by
      exact (congrArg Int.ofNat (show (n+6)*m=(n+2)*m+4*m by rw [←Nat.add_mul])).trans (Int.ofNat_add_ofNat ((n+2)*m) (4*m)).symm
    apply Int.ofNat_le.mp
    change Int.ofNat paid≤Int.ofNat ((n+6)*m)
    rw [paidCast,limCast]
    dsimp only [H]
    rw [layout]
    have mCast:Int.ofNat (6*m)=Int.ofNat (5*m)+Int.ofNat m:=(congrArg Int.ofNat (show 6*m=5*m+m by omega)).trans (Int.ofNat_add_ofNat (5*m) m).symm
    have fourNat:4≤4*m:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 4 mp
    have fourGe:(4:Int)≤Int.ofNat (4*m):=Int.ofNat_le.mpr fourNat
    have nn:0≤Int.ofNat m:=Int.natCast_nonneg m
    rw [mCast]
    omega

end TwoTapes.Physical.Preparation
