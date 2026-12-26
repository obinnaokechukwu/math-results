module
public import WindowTexActualEpochLaneGuideLens
public import WindowTexOriginalActualRetainedReturnsToAuthoredEdge
public import WindowTexOriginalActualRetainedParkedBReverse
public import WindowTexOriginalRetainedRightGuideMaterial
public import WindowTexOriginalResumeNextSlotLowFromActualPaintedFrame
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual signed read has reached its reserved sign cell.
Find W-left (the saved marker is retired), cross to stationary
high and find real stationary left, then the chosen trailing
guide. Only then walk real A1 → A2 using original allocated
slot lows. No emitted prefix or logical head position is
inferred from a signed coordinate. -/
theorem texOriginalActualMovingWritebackStartsEmission {q a b r k : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (low : Fin a → Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (A1 D0 W S trail : Int) (L K m slots : Nat) (mp : 0<m) (kp : 0<K) (slotsPos : 1<slots)
    (atA : c.headA=A1) (atB : c.headB=S) (layout : W=D0+Int.ofNat (4*L)+1) (Sbound:W≤S)
    (trailRange : D0≤trail∧trail≤D0+Int.ofNat (4*L))
    (windowLeft : ∀ z,W≤z → z≤S → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (stationLeft : ∀ z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=D0))
    (trailChart : ∀ z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=trail))
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (allocatedSeed : Configuration 6 a (TexEpochRecordGuideSize r*b)) (allocated : Configuration q a (TexEpochRecordGuideSize r*b))
    (allocatedOrigin : allocatedSeed.headA=A1)
    (guides : TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed slots allocated)
    (readFirst : ∀ y l h,low (putFirst y l h)=l) (readLater : ∀ y l h,low (putLater y l h)=l)
    (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB : Int → Prop)
    (leaseA : ∀ i<slots,∀ t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (leaseB : ∀ z,D0≤z → z≤S → ownsB z) :
    let seekW:=taggedSeekTable .b .reverse (fun _ : Fin a=>false) (texEpochRecordLeftRead hg)
    let cross:=texOriginalActualRetainedLeaveLocalWLeft (a:=a) (b:=TexEpochRecordGuideSize r*b)
    let seekTrail:=taggedSeekTable .b .forward (fun _ : Fin a=>false) (fun w=>texEpochLaneGuideRead D hg w lane.castSucc)
    let p4:=phaseSpliceTable seekW cross (1:Fin 2) (0:Fin 2)
    let p6:=phaseSpliceTable p4 seekW (3:Fin 4) 0
    let p8:=phaseSpliceTable p6 seekTrail (5:Fin 6) 0
    let T:=phaseSpliceTable p8 (texOriginalResumeNextSlotLowTable low) (7:Fin 8) (0:Fin 3)
    let seed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let paid:=(S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)+(1+K*m)
    ReadOnlyBankRun T seed paid (10:Fin 11) (A1+Int.ofNat (K*m)) trail ownsA ownsB := by
  intro seekW cross seekTrail p4 p6 p8 T seed paid
  have width:0<K*m:=Nat.mul_pos kp mp
  have park:ownsA c.headA:=by rw [atA]; simpa using leaseA 0 (by omega) 0 width
  have parkA:ownsA A1:=atA ▸ park
  let H:=D0+Int.ofNat (4*L)
  have highNonneg : (0:Int)≤Int.ofNat (4*L):=Int.ofNat_le.mpr (Nat.zero_le _)
  have exactW:W=H+1:=layout
  have highLo:D0≤H:=by change D0≤D0+Int.ofNat (4*L); omega
  have highHi:H≤S:=by omega
  have wallLo:D0≤W:=by omega
  have first:=texOriginalActualRetainedParkedBReverse (texEpochRecordLeftRead hg) c entry W (by rw [atB]; exact Sbound)
    (by rw [atB]; exact windowLeft) ownsA ownsB park (fun z lo hi=>leaseB z (wallLo.trans lo) (atB ▸ hi))
  rw [atA,atB] at first
  let x : Configuration 2 a _:=⟨0,c.tapeA,c.tapeB,A1,W⟩
  have echo {d : Nat}(tape : Int → Fin d)(z : Int):overwrite tape z (tape z)=tape:=by funext i; by_cases eq:i=z <;> simp [overwrite,eq]
  have leftEnd:run cross x 1=⟨1,c.tapeA,c.tapeB,A1,H⟩:=by
    change step cross x=_
    unfold step
    dsimp [cross,x,texOriginalActualRetainedLeaveLocalWLeft]
    rw [echo,echo]
    change (⟨1,c.tapeA,c.tapeB,A1+0,W+(-1)⟩ : Configuration 2 a (TexEpochRecordGuideSize r*b))=⟨1,c.tapeA,c.tapeB,A1,H⟩
    rw [Int.add_zero,show W+(-1)=H by omega]
  have leftRun:ReadOnlyBankRun cross x 1 1 A1 H ownsA ownsB:=by
    refine ⟨?_,leftEnd,?_⟩
    · intro t ht
      have e:t=0:=by omega
      subst t
      change (0:Fin 2)≠1
      decide
    · intro t ht; rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨parkA,leaseB _ wallLo Sbound⟩
      · rw [leftEnd]; exact ⟨parkA,leaseB _ highLo highHi⟩
  have p4run:=readOnlyBankAppend seekW cross c ((S-W).toNat+1) 1 (1:Fin 2) (0:Fin 2) (1:Fin 2)
    A1 W A1 H ownsA ownsB first leftRun (by decide)
  let z : Configuration 2 a _:=⟨0,c.tapeA,c.tapeB,A1,H⟩
  have stationSeek:=texOriginalActualRetainedParkedBReverse (texEpochRecordLeftRead hg) z rfl D0 highLo
    stationLeft ownsA ownsB parkA (fun v lo hi=>leaseB v lo (hi.trans highHi))
  have time:(H-D0).toNat+1=4*L+1:=by
    have eq:H-D0=Int.ofNat (4*L):=by change D0+Int.ofNat (4*L)-D0=_; omega
    rw [eq,show (Int.ofNat (4*L)).toNat=4*L from Int.toNat_natCast (4*L)]
  rw [time] at stationSeek
  have p6run:=readOnlyBankAppend p4 seekW (phaseSpliceOldCfg 2 c) ((S-W).toNat+1+1) (4*L+1)
    (3:Fin 4) (0:Fin 2) (1:Fin 2) A1 H A1 D0 ownsA ownsB p4run stationSeek (Nat.succ_pos _)
  let s : Configuration 2 a _:=⟨0,c.tapeA,c.tapeB,A1,D0⟩
  have trailing:=texOriginalRetainedActualParentRight (fun w=>texEpochLaneGuideRead D hg w lane.castSucc) s rfl trail trailRange.1
    (fun v lo hi=>trailChart v lo (hi.trans trailRange.2)) ownsA ownsB parkA
    (fun v lo hi=>leaseB v lo (hi.trans (trailRange.2.trans highHi)))
  have trailTable : seekTrail=texOriginalRetainedSeekParentRight (a:=a) (fun w=>texEpochLaneGuideRead D hg w lane.castSucc):=by
    funext q x y
    unfold seekTrail taggedSeekTable texOriginalRetainedSeekParentRight
    by_cases active:q=0
    · simp only [active,ite_true]
      change (if texEpochLaneGuideRead D hg y lane.castSucc=true then (⟨1,x,y,.stay,.stay⟩ : Instruction 2 a (TexEpochRecordGuideSize r*b)) else ⟨0,x,y,.stay,.right⟩)=
        ⟨if texEpochLaneGuideRead D hg y lane.castSucc then 1 else 0,x,y,.stay,if texEpochLaneGuideRead D hg y lane.castSucc then .stay else .right⟩
      cases texEpochLaneGuideRead D hg y lane.castSucc <;> rfl
    · simp only [active,ite_false]
  rw [←trailTable] at trailing
  have trailExact:ReadOnlyBankRun seekTrail s ((trail-D0).toNat+1) 1 A1 trail ownsA ownsB:=trailing
  have p8run:=readOnlyBankAppend p6 seekTrail (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    ((S-W).toNat+1+1+(4*L+1)) ((trail-D0).toNat+1) (5:Fin 6) (0:Fin 2) (1:Fin 2)
    A1 D0 A1 trail ownsA ownsB p6run trailExact (Nat.succ_pos _)
  let v : Configuration 3 a _:=⟨0,c.tapeA,c.tapeB,A1,trail⟩
  have next:=texOriginalResumeNextSlotLowFromActualPaintedFrame K m slots 0 width slotsPos putFirst putLater allocatedSeed allocated guides
    low readFirst readLater v rfl (by simp [v,allocatedOrigin]) guideHeld ownsA ownsB (by rw [allocatedOrigin]; exact leaseA)
    (leaseB trail trailRange.1 (trailRange.2.trans highHi))
  rw [allocatedOrigin] at next
  have nextExact:ReadOnlyBankRun (texOriginalResumeNextSlotLowTable low) v (1+K*m) 2 (A1+Int.ofNat (K*m)) trail ownsA ownsB:=by
    simpa only [Nat.zero_add,Nat.one_mul] using next
  exact readOnlyBankAppend p8 (texOriginalResumeNextSlotLowTable low)
    (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    ((S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)) (1+K*m) (7:Fin 8) (0:Fin 3) (2:Fin 3)
    A1 trail (A1+Int.ofNat (K*m)) trail ownsA ownsB p8run nextExact (by omega)

end TwoTapes.Physical.Preparation
