module
public import WindowTexActualEnlargedMovingEndingGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Pure coordinates of the same enlarged actual moving parent. No
dependent alphabet or dynamic proof context is needed for arithmetic. -/
theorem texActualMovingFailedScanFlagGeometryMaterial (s k K:Nat)(Kroom:8≤K)(A1 Bp:Int):
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let e:=texShortExponent s
    let slots:=2^u
    let N:=k+10
    let D0:=Bp+Int.ofNat s
    let W:=D0+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((N+2)*m)
    let B0:=W+Int.ofNat (((N+1)*m)-1)
    let maxA:=A1+Int.ofNat (slots*(K*m)-1)
    0<m ∧ 2^u*m=L ∧ W=D0+Int.ofNat (4*L)+1 ∧ maxA<A1+Int.ofNat (K*L) ∧
    (∀ i<m,B0+Int.ofNat i<Bc) ∧ Bp+Int.ofNat s≤W ∧ e≤s := by
  intro L m u e slots N D0 W Bc B0 maxA
  have mp:0<m:=Nat.two_pow_pos _
  have width:2^u*m=L:=(texLiteralAllocatorWidthTimesSlots s).1
  have layout:W=D0+Int.ofNat (4*L)+1:=by
    change D0+Int.ofNat (4*L+1)=_
    have h:Int.ofNat (4*L+1)=Int.ofNat (4*L)+1:=(Int.ofNat_add_ofNat _ _).symm
    rw [h,←Int.add_assoc]
  have totalA:slots*(K*m)=K*L:=calc
    _=K*(slots*m):=by ac_rfl
    _=_:=congrArg (fun t:Nat=>K*t) width
  have aTop:maxA<A1+Int.ofNat (K*L):=by
    have nn:0<K*L:=Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    change A1+Int.ofNat (slots*(K*m)-1)<A1+Int.ofNat (K*L)
    rw [totalA]
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _
  have shortRoom:∀ i<m,B0+Int.ofNat i<Bc:=by
    intro i hi
    have pos:0<(N+1)*m:=Nat.mul_pos (Nat.succ_pos N) mp
    have sum:((N+1)*m-1)+i<(N+2)*m:=by
      have step:(N+2)*m=(N+1)*m+m:=by rw [show N+2=N+1+1 by omega,Nat.add_mul,Nat.one_mul]
      omega
    have cast:Int.ofNat (((N+1)*m-1)+i)<Int.ofNat ((N+2)*m):=Int.ofNat_lt.mpr sum
    change W+Int.ofNat (((N+1)*m)-1)+Int.ofNat i<W+Int.ofNat ((N+2)*m)
    rw [Int.add_assoc]
    have addr:W+(Int.ofNat (((N+1)*m)-1)+Int.ofNat i)=W+Int.ofNat (((N+1)*m-1)+i):=congrArg (fun z:Int=>W+z) (Int.ofNat_add_ofNat _ _)
    rw [addr]
    exact Int.add_lt_add_left cast _
  have headerRoom:Bp+Int.ofNat s≤W:=Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
  have scale:e≤s:=by dsimp only [e,texShortExponent]; omega
  exact ⟨mp,width,layout,aTop,shortRoom,headerRoom,scale⟩

end TwoTapes.Physical.Preparation
