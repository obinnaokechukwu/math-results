module
public import WindowTexActualEpochMirrorHighDeposit
public import WindowTexActualEnlargedFirstSignGrantsAndClockMaterial
public import WindowTexActualFirstSignUniformMeasuredMaterial
public import WindowTexActualFirstSignUniformTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual enlarged first sign on the reached post-cleanup
selected local seed. Consume the true physical W guide corridor
and actual short A read, derive all B leases from the original
parent I1 rectangle, retain the original paid uniform bank.
No new navigation field or external sign is assumed. -/
theorem texActualEnlargedFirstSignAtReachedMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (negative : Bool)
    (lo hi : Fin a→Bool) (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (Bp : Int) (K s u m L : Nat) (j : Fin k)
    (kp : 0<k) (mp : 0<m) (up : 0<u) (uScale : u≤2*m) (two : 2*m≤L) (header : s+1≤L)
    (ownsA ownsB writesB : Int→Prop) :
    let n:=k+10
    let S:=n+15
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((n+2)*m)
    let mirror:=Bc-2
    c.headB=mirror →
    (∀ z,W≤z→z<mirror→
      texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W) ∧
      (∀ l,texEpochLaneGuideRead D hg (c.tapeB z) l=decide (l=Fin.last k ∧ z=W+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker D hg (c.tapeB z)=false) →
    (∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m)) →
    (∀ i<m,ownsA (c.headA+Int.ofNat i)) →
    (∀ z,Bp≤z→z<Bp+Int.ofNat (S*L) → ownsB z∧writesB z) →
    let T:=texActualFirstSignUniformTableMaterial D hg negative lo hi j
    let seed : Configuration (19+k) a (TexEpochRecordGuideSize r*b):=⟨⟨0,by omega⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let paid:=(n+12)*m+j.val+2
    let stop : Fin (19+k):=⟨19+k-1,by omega⟩
    let out:=run T seed paid
    let sign:=W+Int.ofNat (8*m+1+j.val)
    TexEpochMeasuredBankCut T seed paid stop ownsA ownsB ∧ paid≤(n+k+13)*L ∧
    out.headA=c.headA ∧ out.headB=sign ∧ out.tapeA=c.tapeA ∧
    texEpochLaneGuideRead D hg (out.tapeB sign) (Fin.last k)=negative ∧
    (∀ z,z≠sign → out.tapeB z=c.tapeB z) ∧
    (∀ z,∀ i,i≠Fin.last k→texEpochLaneGuideRead D hg (out.tapeB z) i=texEpochLaneGuideRead D hg (c.tapeB z) i) ∧
    (∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) := by
  intro n S W Bc mirror pose chart guide aLease rect T seed paid stop out sign
  obtain ⟨room,bGrant,signLease,writeGrant,clock,cap⟩:=
    texActualEnlargedFirstSignGrantsAndClockMaterial Bp k K s u m L j.val kp j.isLt mp up uScale two header ownsB writesB rect
  have fromMirror : W+Int.ofNat (6*m)<c.headB := by rw [pose]; exact room
  have localChart (z : Int) (low : W≤z) (high : z<c.headB) :
      texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W) :=
    (chart z low (by rw [←pose]; exact high)).1
  have wHigh (i : Nat) (inside : i≤6*m) :
      texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m) := by
    have low : W≤W+Int.ofNat i := Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have high : W+Int.ofNat i<mirror := (Int.add_le_add_left (Int.ofNat_le.mpr inside) W).trans_lt room
    have h:=(chart (W+Int.ofNat i) low high).2.1 (Fin.last k)
    refine h.trans ?_
    by_cases eq : i=6*m
    · rw [eq]
      simp
    · have neq : W+Int.ofNat i≠W+Int.ofNat (6*m) := by
        intro bad
        exact eq (Int.ofNat_inj.mp (Int.add_left_cancel bad))
      rw [decide_eq_false (show ¬(Fin.last k=Fin.last k ∧ W+Int.ofNat i=W+Int.ofNat (6*m)) from fun h=>neq h.2),
        decide_eq_false eq]
  have lease (z : Int) (low : W≤z) (high : z≤c.headB) : ownsB z :=
    bGrant z low (by change z≤mirror; rw [←pose]; exact high)
  obtain ⟨cut,atZero,atA,atB,sameA,signRead,exterior,other,leftHeld,rawHeld⟩:=
    texActualFirstSignUniformMeasuredMaterial D hg negative lo hi c entry W m j mp
      fromMirror localChart wHigh guide ownsA ownsB writesB aLease lease signLease writeGrant
  let rawT:=texActualFirstSignRawTableMaterial (b:=b) D hg negative lo hi j.val
  let rawSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (8+(j.val+2)) (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
  let np : 0<6+(8+(j.val+2))+3 := by omega
  let bound : 6+(8+(j.val+2))+3≤19+k := by have h:=j.isLt; omega
  let map:=texActualFirstSignPadTerminalModeMaterial np bound
  let x : Configuration (19+k) a (TexEpochRecordGuideSize r*b):=⟨map rawSeed.state,rawSeed.tapeA,rawSeed.tapeB,rawSeed.headA,rawSeed.headB⟩
  let bill:=1+((c.headB-1)-W).toNat+1+(6*m+1)+(m+m+(m+m)+(j.val+1))+1
  have billEq : bill=paid := by
    unfold bill
    rw [pose]
    exact clock
  have seedEq : x=seed := by
    have h : x.state=⟨0,by omega⟩ := atZero
    exact congrArg (fun i=>({state:=i,tapeA:=c.tapeA,tapeB:=c.tapeB,headA:=c.headA,headB:=c.headB} : Configuration (19+k) _ _)) h
  have tableEq : texActualFirstSignPadTerminalTableMaterial np bound rawT=T := rfl
  have cut' : TexEpochMeasuredBankCut (texActualFirstSignPadTerminalTableMaterial np bound rawT) x bill stop ownsA ownsB := cut
  rw [tableEq,seedEq,billEq] at cut'
  have endEq : run (texActualFirstSignPadTerminalTableMaterial np bound rawT) x bill=out := by
    rw [tableEq,seedEq,billEq]
  refine ⟨cut',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←billEq]
    unfold bill
    rw [pose]
    exact cap
  · rw [←endEq]; exact atA
  · rw [←endEq]; exact atB
  · rw [←endEq]; exact sameA
  · rw [←endEq]; exact signRead
  · intro z hz; rw [←endEq]; exact exterior z hz
  · intro z i hi; rw [←endEq]; exact other z i hi
  · intro z; rw [←endEq]; exact leftHeld z
  · intro z; rw [←endEq]; exact rawHeld z

end TwoTapes.Physical.Preparation
