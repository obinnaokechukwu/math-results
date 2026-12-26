module
public import WindowTexActualFirstReturnCue79ParentLeasesMaterial
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact genuine original parent rectangle grants for the full
distinct enlarged all-lane bank. Logical k stays separate from
physical k+10 and SB=k+25. Every required physical grant follows
from the true parent I1 rectangles, no extra assumed write area. -/
theorem texActualSelectedEnlargedAllLaneGrantsMaterial
    (s k K : Nat) (positive : 0<s) (Kroom : 8≤K)
    (A1 Bp : Int) (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let N:=2^u-2
    let Dp:=Bp+Int.ofNat s
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    0<m ∧ 0<u ∧ u≤2*m ∧ s+1≤L ∧ L=(N+2)*m ∧
    Dp+Int.ofNat (4*L)<Bc-2 ∧ B0+Int.ofNat (m-1)=Bc-2 ∧
    (∀ i<K*L,ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i)) ∧
    (∀ i≤4*L,ownsB (Dp+Int.ofNat i)) ∧
    (∀ z,Dp≤z → z≤Bc-2 → ownsB z) ∧
    (∀ i<m,ownsB (B0+Int.ofNat i)∧writesB (B0+Int.ofNat i)) ∧
    (∀ z,Dp≤z → z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z∧writesB z) :=by
  intro L m u N Dp Bc B0 aRect bRect
  obtain ⟨mp,fit,_eBound,_sBound,bPose,_bSpan,stationRoom,_slot,_approach,_shortB,_caller,_headLease,_recordLease,_corridorA,_corridorB,stationGrant,_tuple,_mirrorGrant⟩:=
    texActualFirstReturnCue79ParentLeasesMaterial s (k+10) K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have up : 0<u:=by change 0<min s (2+s.log2/5); exact Nat.lt_min.mpr ⟨positive,by omega⟩
  have uScale : u≤2*m:=(texLiteralAllocatorWidthTimesSlots s).2
  have two : 2≤2^u:=by
    have h:=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤u from up)
    simpa only [Nat.pow_one] using h
  have slots : N+2=2^u:=by dsimp [N]; omega
  have layout : L=(N+2)*m:=by rw [slots]; exact (texLiteralAllocatorWidthTimesSlots s).1.symm
  have header : s+1≤L:=Nat.succ_le_of_lt Nat.lt_two_pow_self
  have room' : Dp+Int.ofNat (4*L)<Bc-2 :=
    (Int.add_lt_add_left (Int.ofNat_lt.mpr (Nat.lt_succ_self (4*L))) Dp).trans_le stationRoom
  have edge : B0+Int.ofNat (m-1)=Bc-2 :=by
    have pose : Bc=B0+Int.ofNat (m+1):=bPose
    rw [pose]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_sub (show 1≤m by omega)]
    omega
  have lo : Bp≤Dp:=le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have aGrant (i : Nat) (hi : i<K*L) : ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i) :=
    aRect _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le i))) (Int.add_lt_add_left (Int.ofNat_lt.mpr hi) _)
  have bcTop : Bc≤Bp+Int.ofNat ((k+10+15)*L):=by
    have mulFit : (k+10+2)*m≤(k+10+2)*L:=Nat.mul_le_mul_left _ fit
    have expand : (k+10+2)*L=(k+10)*L+2*L:=Nat.add_mul (k+10) 2 L
    have total : (k+10+15)*L=(k+10)*L+15*L:=Nat.add_mul (k+10) 15 L
    have bound : s+4*L+1+(k+10+2)*m≤(k+10+15)*L:=by rw [expand] at mulFit; rw [total]; omega
    change Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)≤Bp+Int.ofNat ((k+10+15)*L)
    have cast:=Int.ofNat_le.mpr bound
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at cast ⊢
    omega
  have shortGrant (i : Nat) (hi : i<m) : ownsB (B0+Int.ofNat i)∧writesB (B0+Int.ofNat i):=by
    have ge : Dp+Int.ofNat (4*L+1)≤B0 :=by
      change Dp+Int.ofNat (4*L+1)≤Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))
      exact Int.add_le_add_left (Int.ofNat_le.mpr (Nat.le_add_right _ _)) _
    have low : Bp≤B0+Int.ofNat i :=lo.trans (le_trans
      (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
      (ge.trans (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))))
    have upper : B0+Int.ofNat i≤Bc-2 :=by
      rw [←edge]
      exact Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
    exact bRect _ low ((upper.trans_lt (by omega : Bc-2<Bc)).trans_le bcTop)
  have parentB (z : Int) (hz : Dp≤z) (upper : z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)) : ownsB z∧writesB z :=by
    have h : 12*L≤(k+10+15)*L:=Nat.mul_le_mul_right L (by omega)
    have cap : s+(4*L+1)+6*m<(k+10+15)*L:=by omega
    have top : Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)<Bp+Int.ofNat ((k+10+15)*L):=by
      change Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat (6*m)<Bp+Int.ofNat ((k+10+15)*L)
      have cast : (Int.ofNat (s+(4*L+1)+6*m):Int)<Int.ofNat ((k+10+15)*L):=Int.ofNat_lt.mpr cap
      simp only [Int.ofNat_eq_natCast,Int.natCast_add] at cast ⊢
      omega
    exact bRect z (lo.trans hz) (upper.trans_lt top)
  exact ⟨mp,up,uScale,header,layout,room',edge,aGrant,fun i hi=>(stationGrant i hi).1,
    fun z hz hi=>(bRect z (lo.trans hz) ((hi.trans_lt (by omega : Bc-2<Bc)).trans_le bcTop)).1,shortGrant,parentB⟩

end TwoTapes.Physical.Preparation
