module
public import WindowTexActualSelectedEnlargedAllLaneGrantsMaterial
public import WindowTexActualFirstCueCounterCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- No separate counter grant is assumed at the first moving
call: the true parent-owned B rectangle includes the actual low
arithmetic digit beyond W-high. -/
theorem texActualEnlargedFirstMovingCounterWriteGrantMaterial
    (s k K : Nat) (positive : 0<s) (Kroom : 8≤K) (A1 Bp : Int)
    (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let _W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    writesB ALo :=by
  intro L m u Dp W Bc ALo aRect bRect
  obtain ⟨_,_,_,header,_,_,_,_,_,_,_,_⟩:=
    texActualSelectedEnlargedAllLaneGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have mFit : m≤L:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le _ _)
  have mulFit:(k+10+2)*m≤(k+10+2)*L:=Nat.mul_le_mul_left _ mFit
  have expand:(k+10+2)*L=(k+10)*L+2*L:=Nat.add_mul (k+10) 2 L
  have total:(k+10+15)*L=(k+10)*L+15*L:=Nat.add_mul (k+10) 15 L
  have header':s+1≤L:=header
  have bound:s+4*L+1+(k+10+2)*m≤(k+10+15)*L:=by rw [expand] at mulFit; rw [total]; omega
  have bcTop:Bc≤Bp+Int.ofNat ((k+10+15)*L):=by
    change Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m)≤Bp+Int.ofNat ((k+10+15)*L)
    have cast:=Int.ofNat_le.mpr bound
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at cast ⊢
    omega
  have above:W+Int.ofNat (6*m)<ALo:=(texActualEnlargedFirstMovingCounterCoordinatesMaterial s (k+10) positive (by omega) Bp).2.1
  have bpW:Bp≤W+Int.ofNat (6*m):=
    (Int.le_add_of_nonneg_right (Int.natCast_nonneg s)).trans
      ((Int.le_add_of_nonneg_right (Int.natCast_nonneg (4*L+1))).trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg (6*m))))
  have under:ALo<Bc:=by
    change Bc-2-Int.ofNat (u-1)<Bc
    have nn:Int.ofNat (u-1)≥0:=Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  exact (bRect ALo (bpW.trans above.le) (under.trans_le bcTop)).2

end TwoTapes.Physical.Preparation
