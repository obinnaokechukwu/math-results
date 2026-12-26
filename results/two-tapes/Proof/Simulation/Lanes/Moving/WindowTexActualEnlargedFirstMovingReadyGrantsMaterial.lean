module
public import WindowTexActualSelectedEnlargedAllLaneGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The first moving slot is A2, so the complete actual ready28
lease follows from the genuine parent I1 rectangle. Arithmetic
corridor and wall author are within the enlarged physical reserve. -/
theorem texActualEnlargedFirstMovingReadyGrantsMaterial
    (s k K : Nat) (positive : 0<s) (Kroom : 8≤K)
    (A1 Bp : Int) (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let m:=2^texShortExponent s
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))
    let A2:=A1+Int.ofNat (K*m)
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    0<m ∧ Bc=W+Int.ofNat ((k+10+2)*m) ∧ B0+Int.ofNat (m-1)=Bc-2 ∧
    (∀ i≤4*m,ownsA (A2+Int.ofNat i)∧writesA (A2+Int.ofNat i)) ∧
    (∀ i<m,ownsB (B0+Int.ofNat i)) ∧
    (∀ z,W+Int.ofNat m≤z → z≤Bc-1 → ownsB z) ∧ writesB (W+Int.ofNat (6*m)) :=by
  intro L m Dp W Bc B0 A2 aRect bRect
  obtain ⟨mp,up,_,_,scale,_,edge,aGrant,_,_,shortGrant,wallGrant⟩:=
    texActualSelectedEnlargedAllLaneGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,corridor,_,_,_⟩:=
    texActualFirstReturnCue79ParentLeasesMaterial s (k+10) K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have two : 2≤2^texShortScale s:=by
    have h:=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤texShortScale s from up)
    simpa only [Nat.pow_one] using h
  have twoM : 2*m≤L:=by
    have scale' : L=(2^texShortScale s-2+2)*m:=scale
    rw [scale']
    have hm:2≤2^texShortScale s-2+2:=by omega
    exact Nat.mul_le_mul_right m hm
  have twoKM:2*(K*m)≤K*L:=by
    have h:=Nat.mul_le_mul_left K twoM
    simpa only [Nat.mul_assoc,Nat.mul_left_comm K 2] using h
  have room:4*m<K*m:=Nat.mul_lt_mul_of_pos_right ((by decide : 4<8).trans_le Kroom) mp
  have layout:Bc=W+Int.ofNat ((k+10+2)*m):=by
    change Dp+Int.ofNat (4*L+1+(k+10+2)*m)=Dp+Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m)
    have split : Int.ofNat (4*L+1+(k+10+2)*m)=Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m):=(Int.ofNat_add_ofNat _ _).symm
    rw [split]
    simp only [Dp,Int.add_assoc]
  have bpW:Bp≤W+Int.ofNat m:=by
    exact (Int.le_add_of_nonneg_right (Int.natCast_nonneg s)).trans
      ((Int.le_add_of_nonneg_right (Int.natCast_nonneg (4*L+1))).trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg m)))
  have corridor' : ∀ z,Bp≤z → z≤Bc → ownsB z:=corridor
  refine ⟨mp,layout,edge,?_,fun i hi=>(shortGrant i hi).1,?_,?_⟩
  · intro i hi
    have inside:K*m+i<K*L:=by omega
    have h:=aGrant (K*m+i) inside
    have eq : A1+Int.ofNat (K*m+i)=A2+Int.ofNat i:=by
      change A1+Int.ofNat (K*m+i)=A1+Int.ofNat (K*m)+Int.ofNat i
      rw [show Int.ofNat (K*m+i)=Int.ofNat (K*m)+Int.ofNat i from (Int.ofNat_add_ofNat _ _).symm,Int.add_assoc]
    rw [eq] at h
    exact h
  · intro z lo hi
    exact corridor' z (bpW.trans lo) (by omega)
  · have wallGrant' : ∀ z,Dp≤z → z≤W+Int.ofNat (6*m) → ownsB z∧writesB z:=wallGrant
    have middle : Dp≤W+Int.ofNat (6*m):=(Int.le_add_of_nonneg_right (Int.natCast_nonneg (4*L+1))).trans
      (Int.le_add_of_nonneg_right (Int.natCast_nonneg (6*m)))
    exact (wallGrant' _ middle le_rfl).2

end TwoTapes.Physical.Preparation
