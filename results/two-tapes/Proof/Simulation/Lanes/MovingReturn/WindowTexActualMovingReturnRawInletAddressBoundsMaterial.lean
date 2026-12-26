module
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texActualMovingReturnRawInletAddressBoundsMaterial (k m u:Nat) (W:Int)
    (mp:0<m) (up:0<u):
    let B0:=W+Int.ofNat (((k+10)+1)*m-1)
    let Bc:=W+Int.ofNat (((k+10)+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    (∀ i<m,B0+Int.ofNat i<Bc-1) ∧ (∀ i<u,ALo+Int.ofNat i<Bc-1) :=by
  intro B0 Bc ALo
  constructor
  · intro i hi
    have prod:0<((k+10)+1)*m:=Nat.mul_pos (Nat.succ_pos _) mp
    have eq:((k+10)+2)*m=((k+10)+1)*m+m:=by
      rw [show k+10+2=k+10+1+1 by omega,Nat.add_mul,Nat.one_mul]
    unfold B0 Bc
    have cast:Int.ofNat (((k+10)+1)*m-1)=Int.ofNat (((k+10)+1)*m)-1:=Int.ofNat_sub (Nat.succ_le_of_lt prod)
    rw [eq,cast]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add]
    omega
  · intro i hi
    unfold ALo
    have cast:Int.ofNat (u-1)=Int.ofNat u-1:=Int.ofNat_sub (Nat.succ_le_of_lt up)
    rw [cast]
    have less:Int.ofNat i<Int.ofNat u:=Int.ofNat_lt.mpr hi
    omega

end TwoTapes.Physical.Preparation
