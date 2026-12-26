module
public import WindowTexActualRootNextEpochCentersMaterial
public import WindowTexActualOuterEpochEnlargedArenaGrantsMaterial
public import WindowTexOriginalActualFixedGlobalPriceFromMeasuredBills
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Every actual paid positive epoch boundary row is included:
grow, selected loader/header and homes, seek/author/dispatch,
then returned selector, header forward, and selected close.
The actual logical lane number is k, not physical n=k+10. -/
theorem texActualOuterPositiveEpochMeasuredBoundaryPriceMaterial
    (k K s startupConstant growPaid loadPaid homePaid closePaid : Nat)
    (growClock : growPaid=7*2^s+2)
    (loadBound : loadPaid≤43*2^(s+1)+5+(k*(20*2^(s+1)+4)+(16*2^(s+1)+3)))
    (homeBound : homePaid≤3*2^(s+1)+2)
    (closeBound : closePaid≤14*2^(s+1)+2+k*(18*2^(s+1)+3)+(3*2^(s+1)+2)) :
    let n:=k+10
    let S:=n+15
    let N:=2^(s+1)
    let price:=texOriginalActualFixedGlobalPrice k K n startupConstant
    let openPaid:=(2*s+2)+(loadPaid+(4*N+1)+homePaid)
    let seekPaid:=1+(s+1)
    let launch:=growPaid+1+(openPaid+1)+(seekPaid+1+(2+1))+1
    let closing:=3+((s+1)+1+(closePaid+1))
    S=k+25 ∧ launch+closing≤price*N :=by
  intro n S N price openPaid seekPaid launch closing
  have nPos : 0<N:=Nat.pow_pos (by decide)
  have nOne : 1≤N:=nPos
  have before : 2^s≤N:=by
    dsimp [N]
    rw [Nat.pow_succ]
    omega
  have date : s+1≤N:=(texActualOuterEpochHeaderLengthMaterial s).trans before
  have gBound : growPaid≤9*N:=by rw [growClock]; omega
  have lCoeff : 20*N+4≤24*N:=by omega
  have lProduct : k*(20*N+4)≤k*(24*N):=Nat.mul_le_mul_left k lCoeff
  have lBound : loadPaid≤59*N+8+k*(24*N):=by
    change loadPaid≤43*N+5+(k*(20*N+4)+(16*N+3)) at loadBound
    omega
  have hBound : homePaid≤3*N+2:=homeBound
  have oBound : openPaid≤79*N+k*(24*N):=by
    dsimp [openPaid]
    omega
  have seekBound : seekPaid≤2*N:=by dsimp [seekPaid]; omega
  have launchBound : launch≤97*N+k*(24*N):=by
    dsimp [launch]
    omega
  have closeLinear : closePaid≤(21+21*k)*N:=
    texActualRootPositiveCloseLinearPriceMaterial N k closePaid nPos closeBound
  have closeExpanded : closePaid≤21*N+k*(21*N):=by
    calc
      closePaid≤(21+21*k)*N:=closeLinear
      _=21*N+k*(21*N):=by rw [Nat.add_mul,Nat.mul_comm 21 k,Nat.mul_assoc]
  have closingBound : closing≤27*N+k*(21*N):=by dsimp [closing]; omega
  have joined : launch+closing≤124*N+k*(24*N)+k*(21*N):=by omega
  have distribute : k*(24*N)+k*(21*N)=k*(45*N):=by
    rw [←Nat.mul_add,←Nat.add_mul]
  have coeff : 124*N+k*(45*N)≤(180+70*k)*N:=by
    have a : 124*N≤180*N:=Nat.mul_le_mul_right N (by decide)
    have b : k*(45*N)≤k*(70*N):=Nat.mul_le_mul_left k (Nat.mul_le_mul_right N (by decide))
    have rhs : (180+70*k)*N=180*N+k*(70*N):=by rw [Nat.add_mul,Nat.mul_comm 70 k,Nat.mul_assoc]
    rw [rhs]
    omega
  have actualPrice : 180+70*k≤price:=(texOriginalActualFixedGlobalPriceCoversBills k K n startupConstant).2.1
  refine ⟨rfl,?_⟩
  calc
    launch+closing≤124*N+k*(24*N)+k*(21*N):=joined
    _=124*N+k*(45*N):=by rw [Nat.add_assoc,distribute]
    _≤(180+70*k)*N:=coeff
    _≤price*N:=Nat.mul_le_mul_right N actualPrice

end TwoTapes.Physical.Preparation
