module
public import WindowTexActualMirrorToStationaryHighAuthorMaterial
public import WindowTexActualEnlargedLocalArenaGeometryMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Bind the distinct actual same-width high-author suffix to
the true enlarged selected physical sign endpoint. Actual
incoming D RecordLeft/RecordEnd are separate physical facts;
earlier sign's real W recordLeft is carried independently.
Only the genuine original I1 physical B rectangle supplies
the scanned ownership and write grants. -/
theorem texActualEnlargedStationaryHighAtReachedMaterial {a b k r : Nat}
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (recordEnd : Fin b→Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (Bp : Int) (K s u m L : Nat) (j : Fin k)
    (kp : 0<k) (mp : 0<m) (up : 0<u) (uScale : u≤2*m) (two : 2*m≤L) (header : s+1≤L)
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA) :
    let n:=k+10
    let S:=n+15
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((n+2)*m)
    let span:=8*m+1+j.val
    let sign:=W+Int.ofNat span
    c.headB=sign →
    (∀ z,W≤z → z<Bc-2 → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W)) →
    (∀ i≤4*L,texEpochRecordLeftRead hg (c.tapeB (Dp+Int.ofNat i))=decide (i=0)) →
    (∀ i≤4*L,recordEnd (stationarySlotOld (texEpochRecordGuidePos hg)
      (c.tapeB (Dp+Int.ofNat i)))=decide (i=4*L)) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat (S*L) → ownsB z∧writesB z) →
    let T:=texActualMirrorToStationaryHighAuthorTableMaterial (a:=a) G hg recordEnd
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let paid:=span+4*L+3
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 7 ownsA ownsB ∧ paid≤(k+11)*L ∧
    out.headA=c.headA ∧ out.headB=Dp ∧ out.tapeA=c.tapeA ∧
    (∀ i≤4*L,texEpochLaneGuideRead G hg (out.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ l : Fin (k+1),l≠Fin.last k → texEpochLaneGuideRead G hg (out.tapeB z) l=
        texEpochLaneGuideRead G hg (c.tapeB z) l) ∧
    (∀ z,(∀ i≤4*L,z≠Dp+Int.ofNat i) → out.tapeB z=c.tapeB z) := by
  intro n S Dp W Bc span sign pose Wchart leftChart endChart rect T seed paid out
  have geo:=texActualEnlargedLocalArenaGeometryMaterial Bp k K s u m L j.val kp j.isLt mp up uScale two header
  have bound : sign<Bc-1 := geo.2.2.2.2.2.1
  have endRect : Bc+Int.ofNat (S*m)≤Bp+Int.ofNat (S*L) := geo.2.2.2.2.2.2.1
  have top : Bc<Bp+Int.ofNat (S*L) := by
    have h : 0<Int.ofNat (S*m) := Int.ofNat_lt.mpr (Nat.mul_pos (by dsimp [S,n]; omega) mp)
    omega
  have spanPos : 0<span := by dsimp [span]; omega
  have atHigh : c.headB=Dp+Int.ofNat (4*L+1+span) := by
    rw [pose]
    change Dp+Int.ofNat (4*L+1)+Int.ofNat span=_
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
  have claim (i : Nat) (hi : i<span) :
      texEpochRecordLeftRead hg (c.tapeB (Dp+Int.ofNat (4*L+1+i)))=decide (i=0) := by
    have address : Dp+Int.ofNat (4*L+1+i)=W+Int.ofNat i := by
      change Dp+Int.ofNat (4*L+1+i)=Dp+Int.ofNat (4*L+1)+Int.ofNat i
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
    rw [address]
    have low : W≤W+Int.ofNat i := Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have before : W+Int.ofNat i<Bc-2 := by
      have h : (Int.ofNat i:Int)<Int.ofNat span := Int.ofNat_lt.mpr hi
      change W+Int.ofNat span<Bc-1 at bound
      omega
    refine (Wchart _ low before).trans (decide_eq_decide.mpr ?_)
    constructor
    · intro h
      exact Int.ofNat_inj.mp (Int.add_left_cancel (h.trans (Int.add_zero W).symm))
    · intro h
      subst i
      exact Int.add_zero _
  have owned (i : Nat) (hi : i≤4*L+1+span) :
      ownsB (Dp+Int.ofNat i) ∧ writesB (Dp+Int.ofNat i) := by
    apply rect
    · change Bp≤Bp+Int.ofNat s+Int.ofNat i
      have hs : 0≤Int.ofNat s := Int.ofNat_le.mpr (Nat.zero_le _)
      have hi' : 0≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le _)
      omega
    · have h : Dp+Int.ofNat i≤sign := by
        rw [←pose,atHigh]
        exact Int.add_le_add_left (Int.ofNat_le.mpr hi) Dp
      omega
  obtain ⟨cut,atA,atB,sameA,high,held,outside,_prior⟩:=
    texActualMirrorToStationaryHighAuthorMeasuredMaterial G hg recordEnd c Dp L span spanPos entry atHigh
      claim leftChart endChart ownsA ownsB writesB park
      (fun i hi=>(owned i hi).1) (fun i hi=>(owned i (by omega)).2)
  have cap : paid≤(k+11)*L := by
    have hL : 1≤L := by omega
    have step : 8*m≤4*L := by omega
    have jBound : j.val+4≤k+3 := by have h:=j.isLt; omega
    have rem : j.val+4≤(k+3)*L := le_trans jBound
      (by have h:=Nat.mul_le_mul_left (k+3) hL; simpa only [Nat.mul_one] using h)
    dsimp [paid,span]
    calc
      8*m+1+j.val+4*L+3≤8*L+(k+3)*L := by omega
      _=(8+(k+3))*L := (Nat.add_mul _ _ _).symm
      _=(k+11)*L := congrArg (fun d : Nat=>d*L) (by omega)
  exact ⟨cut,cap,atA,atB,sameA,high,held,outside⟩

end TwoTapes.Physical.Preparation
