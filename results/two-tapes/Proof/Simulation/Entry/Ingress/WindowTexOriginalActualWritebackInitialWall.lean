module
public import WindowTexOriginalActualStationaryHighCueRetires
public import WindowTexOriginalActualRetainedParkedBReverse
public import WindowTexOriginalActualRetainedFindsWFromEdge
public import WindowTexOriginalActualShiftFindsActiveStageInlet
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real post-countdown writeback inlet. The saved marker must
already have been retired (or never authored in the last branch).
From local arithmetic low, seek the original W-left, step once
to physical stationary high, clear the initial stationary-high
cue, then return to W-left and seek W-high within W.
No nonlogical sign reserve is searched. -/
theorem texOriginalActualWritebackInitialWall {a b r k : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (D0 W : Int) (L m : Nat) (mp : 0<m) (layout : W=D0+Int.ofNat (4*L)+1)
    (near : W≤c.headB)
    (left : ∀ z,W≤z → z≤c.headB → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (wall : ∀ z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (station : ∀ z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=D0+Int.ofNat (4*L)))
    (ownsA ownsB writesB : Int → Prop) (park : ownsA c.headA)
    (lease : ∀ z,D0≤z → (z≤c.headB∨z≤W+Int.ofNat (6*m)) → ownsB z)
    (grant : writesB (D0+Int.ofNat (4*L))) :
    let seek:=taggedSeekTable .b .reverse (fun _ : Fin a=>false) (texEpochRecordLeftRead hg)
    let crossLeft:=texOriginalActualRetainedLeaveLocalWLeft (a:=a) (b:=TexEpochRecordGuideSize r*b)
    let erase:=texOriginalActualStationaryEdgeTable (a:=a) D hg false
    let crossRight:=texOriginalActualRetainedLeaveStationaryEdge (a:=a) (b:=TexEpochRecordGuideSize r*b)
    let wallSeek:=texOriginalActualShiftChildRightSeek (a:=a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    let p4:=phaseSpliceTable seek crossLeft (1:Fin 2) (0:Fin 2)
    let p6:=phaseSpliceTable p4 erase (3:Fin 4) (0:Fin 2)
    let p8:=phaseSpliceTable p6 crossRight (5:Fin 6) (0:Fin 2)
    let T:=phaseSpliceTable p8 wallSeek (7:Fin 8) (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let paid:=(c.headB-W).toNat+1+1+1+1+(6*m+1)
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=9 ∧ y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧ y.tapeA=c.tapeA ∧
    (∀ z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (y.tapeB z) (Fin.last k)=false) ∧
    (∀ z,z≠D0+Int.ofNat (4*L) → y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠Fin.last k → texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) := by
  intro seek crossLeft erase crossRight wallSeek p4 p6 p8 T seed paid R y
  let high:=D0+Int.ofNat (4*L)
  have Wrel : W=high+1 := layout
  have highNonneg : D0≤high := by
    have nn : 0≤Int.ofNat (4*L) := Int.ofNat_le.mpr (Nat.zero_le _)
    change D0≤D0+Int.ofNat (4*L)
    omega
  have Wabove : D0≤W := by omega
  have highLe : high≤c.headB := by omega
  have ownHigh : ownsB high := lease high highNonneg (Or.inl highLe)
  have ownW : ownsB W := lease W Wabove (Or.inl near)
  let d:=(c.headB-W).toNat+1
  have sought:=texOriginalActualRetainedParkedBReverse (texEpochRecordLeftRead hg) c entry W near left ownsA ownsB park
    (fun z lo hi=>lease z (Wabove.trans lo) (Or.inl hi))
  let st:=run seek c d
  let x : Configuration 2 a _:=⟨0,c.tapeA,c.tapeB,c.headA,W⟩
  have stExact : st=⟨1,c.tapeA,c.tapeB,c.headA,W⟩ := sought.2.1
  have xExact:phaseSpliceView (0:Fin 2) st=x:=by rw [stExact] ; rfl
  have echo {n : Nat}(tape : Int → Fin n)(z : Int):overwrite tape z (tape z)=tape:=by funext i; by_cases eq:i=z <;> simp [overwrite,eq]
  have leftEnd:run crossLeft x 1=⟨1,c.tapeA,c.tapeB,c.headA,high⟩:=by
    change step crossLeft x=_
    unfold step
    dsimp [crossLeft,x,texOriginalActualRetainedLeaveLocalWLeft]
    rw [echo,echo]
    change (⟨1,c.tapeA,c.tapeB,c.headA+0,W+(-1)⟩ : Configuration 2 a _)=_
    rw [Int.add_zero,show W+(-1)=high by omega]
  have leftRun:ReadOnlyBankRun crossLeft x 1 1 c.headA high ownsA ownsB:=by
    refine ⟨?_,leftEnd,?_⟩
    · intro t ht
      have eq : t=0 := Nat.lt_one_iff.mp ht
      subst t
      change (0:Fin 2)≠1
      decide
    · intro t ht; rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨park,ownW⟩
      · rw [leftEnd]; exact ⟨park,ownHigh⟩
  have first:=readOnlyBankAppend seek crossLeft c d 1 (1:Fin 2) (0:Fin 2) (1:Fin 2) c.headA W c.headA high ownsA ownsB sought leftRun (by decide)
  let pOut : Configuration 4 a _:=⟨3,c.tapeA,c.tapeB,c.headA,high⟩
  let z:=phaseSpliceView (0:Fin 2) pOut
  obtain ⟨mode,aa,bb,ta,cleared,off,other,newLeft,newRaw,visit⟩:=
    texOriginalActualStationaryEdgeOnePaid D hg false z rfl ownsA ownsB writesB park
      ownHigh grant
  let marked:=run erase z 1
  have mFirst:TexOriginalMeasuredWriteBank p4 (phaseSpliceOldCfg 2 c) (d+1) pOut ownsA ownsB:=⟨first.1,first.2.1,first.2.2⟩
  have markedMode : marked.state=1 := mode
  have mErase:TexOriginalMeasuredWriteBank erase z 1 marked ownsA ownsB:=by
    refine ⟨?_,rfl,visit⟩
    intro t ht
    have eq : t=0 := Nat.lt_one_iff.mp ht
    subst t
    change (0:Fin 2)≠marked.state
    rw [markedMode]
    decide
  have j1:=texOriginalMeasuredWriteBankAppend p4 erase (phaseSpliceOldCfg 2 c) pOut (0:Fin 2) marked (d+1) 1 (by decide) ownsA ownsB mFirst mErase
  let v:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 4 marked)
  have vA : v.headA=c.headA := aa
  have vB : v.headB=high := bb
  have rightEnd:run crossRight v 1=⟨1,marked.tapeA,marked.tapeB,c.headA,W⟩:=by
    change step crossRight v=_
    unfold step
    dsimp only [crossRight,texOriginalActualRetainedLeaveStationaryEdge]
    rw [show v.state=0 from rfl,ite_eq_left rfl,echo,echo]
    change (⟨1,marked.tapeA,marked.tapeB,v.headA+0,v.headB+1⟩ : Configuration 2 a _)=_
    rw [Int.add_zero,vA,vB,←Wrel]
  have mRight:TexOriginalMeasuredWriteBank crossRight v 1 (run crossRight v 1) ownsA ownsB:=by
    refine ⟨?_,rfl,?_⟩
    · intro t ht
      have eq : t=0 := Nat.lt_one_iff.mp ht
      subst t
      rw [rightEnd]
      change (0:Fin 2)≠1
      decide
    · intro t ht; rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact visit 1 le_rfl
      · rw [rightEnd]; exact ⟨park,ownW⟩
  have j2:=texOriginalMeasuredWriteBankAppend p6 crossRight (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    (phaseSpliceNewCfg 4 marked) (0:Fin 2) (run crossRight v 1) (d+1+1) 1 (by decide) ownsA ownsB j1 mRight
  rw [show (phaseSpliceNewCfg 4 marked).state=5 from congrArg (phaseSpliceNewMode 4) mode] at j2
  let w:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 6 (run crossRight v 1))
  have wA:w.headA=c.headA:=by rw [show w.headA=(run crossRight v 1).headA from rfl,rightEnd]
  have wB:w.headB=W:=by rw [show w.headB=(run crossRight v 1).headB from rfl,rightEnd]
  have wTape:w.tapeB=marked.tapeB:=by rw [show w.tapeB=(run crossRight v 1).tapeB from rfl,rightEnd]
  have row(x : Fin a)(v : Fin (TexEpochRecordGuideSize r*b)):wallSeek 0 x v=
      ⟨if texEpochLaneGuideRead D hg v (Fin.last k) then 1 else 0,x,v,.stay,
      if texEpochLaneGuideRead D hg v (Fin.last k) then .stay else .right⟩:=rfl
  have addr (i : Nat) : signedRulerAddress w.headB .right i=W+Int.ofNat i := by
    rw [wB]
    change W+1*Int.ofNat i=_
    rw [Int.one_mul]
  have interval (i : Nat) (hi:i<6*m+1) :
      W≤W+Int.ofNat i ∧ W+Int.ofNat i≤W+Int.ofNat (6*m) := by
    have nn : 0≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le _)
    have cap : Int.ofNat i≤Int.ofNat (6*m) := Int.ofNat_le.mpr (by omega)
    omega
  have offHigh (v : Int) (ne:v≠high) : marked.tapeB v=c.tapeB v := off v ne
  have seen(i : Nat)(hi:i<6*m+1):texEpochLaneGuideRead D hg (w.tapeB (signedRulerAddress w.headB .right i)) (Fin.last k)=decide (i+1=6*m+1):=by
    rw [wTape,addr,offHigh _ (by have h:=(interval i hi).1; omega)]
    refine (wall _ (interval i hi).1 (interval i hi).2).trans (decide_eq_decide.mpr ?_)
    constructor
    · intro h
      have same : i=6*m := Int.ofNat_inj.mp (Int.add_left_cancel h)
      omega
    · intro h
      have same : i=6*m := by omega
      rw [same]
  obtain ⟨we,wm,wb,wh⟩:=texMeasuredParkedBSeek wallSeek 0 1 (fun v=>texEpochLaneGuideRead D hg v (Fin.last k)) .right row w (6*m+1)
    (Nat.succ_pos _) rfl seen ownsA ownsB (wA.symm ▸ park)
    (fun i hi=>by rw [addr]; exact lease _ (Wabove.trans (interval i hi).1) (Or.inr (interval i hi).2))
  let out:=run wallSeek w (6*m+1)
  have mWall:TexOriginalMeasuredWriteBank wallSeek w (6*m+1) out ownsA ownsB:=
    ⟨by rw [wm]; intro t ht; rw [we t ht]; decide,rfl,fun t ht=>(wh t ht).2.2.2⟩
  have full:=texOriginalMeasuredWriteBankAppend p8 wallSeek (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    (phaseSpliceNewCfg 6 (run crossRight v 1)) (0:Fin 2) out (d+1+1+1) (6*m+1) (Nat.succ_pos _) ownsA ownsB j2 mWall
  rw [show (phaseSpliceNewCfg 6 (run crossRight v 1)).state=7 by rw [rightEnd]; rfl] at full
  have pose:y=phaseSpliceNewCfg 8 out:=full.atStop
  have rawFinal:y.tapeB=marked.tapeB:=by rw [pose]; exact (wh _ le_rfl).2.2.1.trans wTape
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]
    exact full
  · rw [pose]; exact congrArg (phaseSpliceNewMode 8) wm
  · rw [pose]; exact (wh _ le_rfl).1.trans wA
  · rw [pose]
    change out.headB=W+Int.ofNat (6*m)
    have h : out.headB=signedRulerAddress w.headB .right (6*m+1-1) := wb
    rw [show 6*m+1-1=6*m by omega,addr] at h
    exact h
  · rw [pose]
    change out.tapeA=c.tapeA
    have h : out.tapeA=w.tapeA := (wh _ le_rfl).2.1
    rw [h,show w.tapeA=(run crossRight v 1).tapeA from rfl,rightEnd]
    exact ta
  · intro q lo hi; rw [rawFinal]
    by_cases eq:q=high
    · rw [eq]; exact cleared
    · rw [offHigh q eq,station q lo hi,decide_eq_false eq]
  · intro q away; rw [rawFinal]; exact off q away
  · intro q j hj; rw [rawFinal]; exact other q j hj
  · intro q; rw [rawFinal]; exact newLeft q
  · intro q; rw [rawFinal]; exact newRaw q

end TwoTapes.Physical.Preparation
